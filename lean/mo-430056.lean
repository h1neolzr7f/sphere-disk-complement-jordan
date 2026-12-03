import OMAStatements.S_mo_430056

open Set Topology Metric OMA.S_mo_430056

section PlanarSeparation

/-- Embed an integer grid point `(x, y)` into `ℂ` as `x + y * I`. -/
def gridToC (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

/-- Unit-step adjacency on the integer grid `ℤ × ℤ`. -/
def gridAdj (p q : ℤ × ℤ) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
  (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))

/-- The closed line segment in `ℂ` between two grid points `p` and `q`. -/
def gridSegC (p q : ℤ × ℤ) : Set ℂ :=
  { z : ℂ | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = ((1 - t : ℝ) : ℂ) * gridToC p + (t : ℂ) * gridToC q }

/-- Cyclic successor index in `Fin n`. -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))⟩

/-- The geometric trace in `ℂ` of a cyclic list of grid vertices. -/
def gridCycleTrace (L : List (ℤ × ℤ)) : Set ℂ :=
  ⋃ i : Fin L.length, gridSegC (L.get i) (L.get (nextIdx i))

/-- Predicate for a grid edge crossing the open horizontal ray `{ (t, 1/2) | t < 1 }`. -/
def crossesLeftRay (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∧ p.1 < 1 ∧ ((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0))

instance (p q : ℤ × ℤ) : Decidable (crossesLeftRay p q) := by
  unfold crossesLeftRay
  infer_instance

/--
Helper 1 (Combinatorial Brick-Wall Boundary Cycle):
Given compact `F₁ ⊆ ℂ` containing `⟨1, 1/2⟩` and closed `F₂ ⊆ ℂ` at distance ≥ 10 from `F₁`,
there exists a simple grid cycle `L` in `ℤ × ℤ` disjoint from `F₁ ∪ F₂` that crosses the
horizontal ray `{ (t, 1/2) | t < 1 }` an odd number of times.

Proof blueprint:
1. Tile `ℝ²` by staggered 2×1 bricks `B(i, j) = [2i + (j % 2), 2i + (j % 2) + 2] × [j, j + 1]`
   (using `Int.emod j 2 ∈ {0, 1}`). Center of `B(i, j)` is `(2i + (j % 2) + 1, j + 1/2)`.
2. Let `S : Finset (ℤ × ℤ)` be all bricks `(i, j)` whose center is within `ℓ∞`-distance ≤ 2
   of some point in `F₁`. Since `F₁` is compact (bounded), `S` is finite, and `(0, 0) ∈ S`
   (center `(1, 1/2) ∈ F₁`).
3. Define the undirected boundary graph `G = ∂S` of unit grid edges separating one brick in `S`
   from one brick outside `S`. Every vertex `(u, v) ∈ ℤ²` has degree 3 in the brick-wall grid
   (horizontal neighbors `(u±1, v)` and one vertical neighbor depending on `(u + v) % 2`),
   so in `∂S` every vertex has degree 0 or 2!
4. Any point on an edge of `∂S` belongs to both adjacent bricks, hence cannot be in `F₁`
   (else both bricks are in `S`), and is within Euclidean distance `√(3² + 2.5²) < 4 < 10` of
   some point in `F₁`, hence cannot be in `F₂`. Thus `∂S` is disjoint from `F₁ ∪ F₂`.
5. Every finite simple graph with all degrees in `{0, 2}` decomposes into a finite edge-disjoint
   (and vertex-disjoint) union of simple cycles of length ≥ 3.
6. The edges of `∂S` crossing `{ (t, 1/2) | t < 1 }` are exactly vertical edges `(2k, 0) ↔ (2k, 1)`
   for `k ≤ 0` where `(k - 1, 0) ∈ S` XOR `(k, 0) ∈ S`. By finite telescoping from `(-N, 0) ∉ S`
   to `(0, 0) ∈ S`, the total count in `∂S` is ODD, so at least one cycle `L` has an ODD count.
-/
lemma brick_wall_cycle_exists
    {F₁ F₂ : Set ℂ} (hF₁ : IsCompact F₁) (hF₂ : IsClosed F₂)
    (h0 : (⟨1, (1 : ℝ) / 2⟩ : ℂ) ∈ F₁)
    (hdist : ∀ p ∈ F₁, ∀ q ∈ F₂, (10 : ℝ) ≤ ‖p - q‖) :
    ∃ L : List (ℤ × ℤ),
      3 ≤ L.length ∧
      L.Nodup ∧
      (∀ i : Fin L.length, gridAdj (L.get i) (L.get (nextIdx i))) ∧
      Disjoint (gridCycleTrace L) (F₁ ∪ F₂) ∧
      Odd (Finset.univ.filter fun i : Fin L.length =>
        crossesLeftRay (L.get i) (L.get (nextIdx i))).card := by
  have _ := hF₂
  -- Helper A: A grid segment inside a 2×1 brick stays within ℓ∞-distance (1, 1/2) of its center.
  have hSeg_in_brick : ∀ (p q b : ℤ × ℤ),
      (2 * b.1 + b.2 % 2 ≤ p.1 ∧ p.1 ≤ 2 * b.1 + b.2 % 2 + 2 ∧
       2 * b.1 + b.2 % 2 ≤ q.1 ∧ q.1 ≤ 2 * b.1 + b.2 % 2 + 2 ∧
       b.2 ≤ p.2 ∧ p.2 ≤ b.2 + 1 ∧ b.2 ≤ q.2 ∧ q.2 ≤ b.2 + 1) →
      ∀ z ∈ gridSegC p q,
        |z.re - ((2 * b.1 + b.2 % 2 + 1 : ℤ) : ℝ)| ≤ 1 ∧
        |z.im - ((b.2 : ℝ) + (1 : ℝ) / 2)| ≤ (1 : ℝ) / 2 := by
    rintro p q b ⟨hp1l, hp1u, hq1l, hq1u, hp2l, hp2u, hq2l, hq2u⟩ z ⟨t, ht0, ht1, rfl⟩
    have hre_eq : (((1 - t : ℝ) : ℂ) * gridToC p + (t : ℂ) * gridToC q).re =
        (1 - t) * (p.1 : ℝ) + t * (q.1 : ℝ) := by simp [gridToC]
    have him_eq : (((1 - t : ℝ) : ℂ) * gridToC p + (t : ℂ) * gridToC q).im =
        (1 - t) * (p.2 : ℝ) + t * (q.2 : ℝ) := by simp [gridToC]
    rw [hre_eq, him_eq]
    have hp1lR : ((2 * b.1 + b.2 % 2 : ℤ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1l
    have hp1uR : (p.1 : ℝ) ≤ ((2 * b.1 + b.2 % 2 : ℤ) : ℝ) + 2 := by exact_mod_cast hp1u
    have hq1lR : ((2 * b.1 + b.2 % 2 : ℤ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1l
    have hq1uR : (q.1 : ℝ) ≤ ((2 * b.1 + b.2 % 2 : ℤ) : ℝ) + 2 := by exact_mod_cast hq1u
    have hp2lR : (b.2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2l
    have hp2uR : (p.2 : ℝ) ≤ (b.2 : ℝ) + 1 := by exact_mod_cast hp2u
    have hq2lR : (b.2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2l
    have hq2uR : (q.2 : ℝ) ≤ (b.2 : ℝ) + 1 := by exact_mod_cast hq2u
    have hcast1 : ((2 * b.1 + b.2 % 2 + 1 : ℤ) : ℝ) = ((2 * b.1 + b.2 % 2 : ℤ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast1]
    exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  -- Helper B: Parity of flips in a finite boolean sequence.
  have hFlips_odd : ∀ (N : ℕ) (f : ℕ → Bool),
      Odd ((Finset.range N).filter (fun m => f m ≠ f (m + 1))).card ↔ f 0 ≠ f N := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hflip : f N ≠ f (N + 1)
      · rw [if_pos hflip, Finset.card_insert_of_notMem (by simp)]
        constructor
        · intro hOdd
          have hNotOdd : ¬ Odd ((Finset.range N).filter (fun m => f m ≠ f (m + 1))).card := by
            rcases hOdd with ⟨k, hk⟩; rintro ⟨j, hj⟩; omega
          have heq : f 0 = f N := by
            by_contra hne; exact hNotOdd (ih.mpr hne)
          rw [heq]; exact hflip
        · intro hne
          have hEven : Even ((Finset.range N).filter (fun m => f m ≠ f (m + 1))).card := by
            rw [← Nat.not_odd_iff_even, ih]
            cases h0b : f 0 <;> cases hNb : f N <;> cases hN1b : f (N + 1) <;>
              simp [h0b, hNb, hN1b] at hflip hne ⊢
          rcases hEven with ⟨k, hk⟩
          exact ⟨k, by omega⟩
      · rw [if_neg hflip]
        have heq : f N = f (N + 1) := by simpa using hflip
        rw [← heq]
        exact ih
  -- Helper C: Extracting a simple cycle of length ≥ 3 with odd crossing count from a bijection.
  have hExtractGen : ∀ (V : Finset (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ × ℤ),
      (∀ p ∈ V, f p ∈ V) →
      (∀ p ∈ V, g p ∈ V) →
      (∀ p ∈ V, g (f p) = p) →
      (∀ p ∈ V, f (g p) = p) →
      (∀ p ∈ V, f p ≠ p) →
      (∀ p ∈ V, f (f p) ≠ p) →
      Odd (V.filter (fun p => crossesLeftRay p (f p))).card →
      ∃ L : List (ℤ × ℤ),
        3 ≤ L.length ∧
        L.Nodup ∧
        (∀ i : Fin L.length, L.get i ∈ V ∧ L.get (nextIdx i) = f (L.get i)) ∧
        Odd (Finset.univ.filter fun i : Fin L.length =>
          crossesLeftRay (L.get i) (L.get (nextIdx i))).card := by
    intro V f g hVf hVg hgf hfg hf1 hf2 hOddV
    suffices hInd : ∀ n : ℕ, ∀ A : Finset (ℤ × ℤ),
        A.card = n → A ⊆ V → (∀ p ∈ A, f p ∈ A) → (∀ p ∈ A, g p ∈ A) →
        Odd (A.filter (fun p => crossesLeftRay p (f p))).card →
        ∃ L : List (ℤ × ℤ),
          3 ≤ L.length ∧ L.Nodup ∧
          (∀ i : Fin L.length, L.get i ∈ V ∧ L.get (nextIdx i) = f (L.get i)) ∧
          Odd (Finset.univ.filter fun i : Fin L.length =>
            crossesLeftRay (L.get i) (L.get (nextIdx i))).card by
      exact hInd V.card V rfl (Finset.Subset.refl V) hVf hVg hOddV
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hcard hAV hAf hAg hOddA
      have hAne : A.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        simp at hOddA
      obtain ⟨v₀, hv₀⟩ := hAne
      have hiter_mem : ∀ m : ℕ, f^[m] v₀ ∈ A := by
        intro m
        induction m with
        | zero => exact hv₀
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hAf _ ihm
      have hiter_cancel : ∀ m : ℕ, ∀ x y, x ∈ A → y ∈ A → f^[m] x = f^[m] y → x = y := by
        intro m
        induction m with
        | zero => intro x y _ _ h; exact h
        | succ m ihm =>
          intro x y hx hy heq
          have hx' : f^[m] x ∈ A := by
            clear heq ihm hy
            induction m with
            | zero => exact hx
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hAf _ ihk
          have hy' : f^[m] y ∈ A := by
            clear heq ihm hx hx'
            induction m with
            | zero => exact hy
            | succ k ihk => rw [Function.iterate_succ_apply']; exact hAf _ ihk
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
          have hstep_eq : f^[m] x = f^[m] y := by
            have := congrArg g heq
            rwa [hgf _ (hAV hx'), hgf _ (hAV hy')] at this
          exact ihm x y hx hy hstep_eq
      have hperiod_ex : ∃ m : ℕ, 0 < m ∧ f^[m] v₀ = v₀ := by
        have hlt : A.card < (Finset.univ : Finset (Fin (A.card + 1))).card := by simp
        obtain ⟨a, _, b, _, hab, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
            (f := fun i : Fin (A.card + 1) => f^[i.1] v₀)
            (fun i _ => hiter_mem i.1)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
        · refine ⟨b.1 - a.1, by omega, ?_⟩
          apply hiter_cancel a.1 (f^[b.1 - a.1] v₀) v₀ (hiter_mem _) hv₀
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt'.le]
          exact heq.symm
        · refine ⟨a.1 - b.1, by omega, ?_⟩
          apply hiter_cancel b.1 (f^[a.1 - b.1] v₀) v₀ (hiter_mem _) hv₀
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt'.le]
          exact heq
      set k : ℕ := Nat.find hperiod_ex
      have hk_pos : 0 < k := (Nat.find_spec hperiod_ex).1
      have hk_eq : f^[k] v₀ = v₀ := (Nat.find_spec hperiod_ex).2
      have hk_min : ∀ m : ℕ, 0 < m → m < k → f^[m] v₀ ≠ v₀ := fun m hm hmk heq =>
        Nat.find_min hperiod_ex hmk ⟨hm, heq⟩
      have hk_ge3 : 3 ≤ k := by
        by_contra hlt3
        have hk_cases : k = 1 ∨ k = 2 := by omega
        rcases hk_cases with hk1 | hk2
        · exact hf1 v₀ (hAV hv₀) (by simpa [hk1] using hk_eq)
        · exact hf2 v₀ (hAV hv₀) (by simpa [hk2] using hk_eq)
      let L : List (ℤ × ℤ) := List.ofFn (fun i : Fin k => f^[i.1] v₀)
      have hL_len : L.length = k := List.length_ofFn
      have hL_get : ∀ i : Fin L.length, L.get i = f^[i.1] v₀ := fun i => by simp [L]
      have hL_nodup : L.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        rw [hL_get i, hL_get j] at hij
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
        · have hper : f^[j.1 - i.1] v₀ = v₀ := by
            apply hiter_cancel i.1 (f^[j.1 - i.1] v₀) v₀ (hiter_mem _) hv₀
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt'.le]
            exact hij.symm
          exact hk_min (j.1 - i.1) (by omega) (by omega) hper
        · have hper : f^[i.1 - j.1] v₀ = v₀ := by
            apply hiter_cancel j.1 (f^[i.1 - j.1] v₀) v₀ (hiter_mem _) hv₀
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt'.le]
            exact hij
          exact hk_min (i.1 - j.1) (by omega) (by omega) hper
      have hL_step : ∀ i : Fin L.length, L.get (nextIdx i) = f (L.get i) := by
        intro i
        rw [hL_get (nextIdx i), hL_get i]
        change f^[(i.1 + 1) % L.length] v₀ = f (f^[i.1] v₀)
        have hi2 := i.2
        by_cases hlt' : i.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hlt', Function.iterate_succ_apply']
        · have heq : i.1 + 1 = L.length := by omega
          have hk_eq' : f^[L.length] v₀ = v₀ := by rw [hL_len]; exact hk_eq
          rw [heq, Nat.mod_self, Function.iterate_zero_apply]
          calc v₀ = f^[L.length] v₀ := hk_eq'.symm
            _ = f^[i.1 + 1] v₀ := congrArg (fun m => f^[m] v₀) heq.symm
            _ = f (f^[i.1] v₀) := Function.iterate_succ_apply' f i.1 v₀
      have hL_memA : ∀ i : Fin L.length, L.get i ∈ A := fun i => by
        rw [hL_get i]; exact hiter_mem i.1
      let C : Finset (ℤ × ℤ) := L.toFinset
      have hCA : C ⊆ A := by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
        exact hL_memA i
      have hC_ne : C.Nonempty :=
        ⟨L.get ⟨0, by omega⟩, List.mem_toFinset.mpr (List.get_mem L ⟨0, by omega⟩)⟩
      have hC_f : ∀ p ∈ C, f p ∈ C := by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
        rw [← hL_step i, List.mem_toFinset]
        exact List.get_mem L (nextIdx i)
      have hC_g : ∀ p ∈ C, g p ∈ C := by
        intro p hp
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp)
        let j : Fin L.length := ⟨(i.1 + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
        have hj_next : nextIdx j = i := by
          ext
          change ((i.1 + L.length - 1) % L.length + 1) % L.length = i.1
          have hi2 := i.2
          by_cases hi0 : i.1 = 0
          · rw [hi0, zero_add]
            have h1 : (L.length - 1) % L.length = L.length - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
          · have h1 : i.1 + L.length - 1 = L.length + (i.1 - 1) := by omega
            have h2 : (i.1 - 1) % L.length = i.1 - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1, Nat.add_mod_left, h2, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi2]
        have hg_eq : g (L.get i) = L.get j := by
          rw [← hj_next, hL_step j, hgf (L.get j) (hAV (hL_memA j))]
        rw [hg_eq, List.mem_toFinset]
        exact List.get_mem L j
      have hC_card_eq : (C.filter (fun p => crossesLeftRay p (f p))).card =
          (Finset.univ.filter fun i : Fin L.length =>
            crossesLeftRay (L.get i) (L.get (nextIdx i))).card := by
        symm
        refine Finset.card_bij (fun i _ => L.get i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨List.mem_toFinset.mpr (List.get_mem L i), by rw [← hL_step i]; exact hi.2⟩
        · intro i₁ _ i₂ _ heq
          exact (List.nodup_iff_injective_get.mp hL_nodup) heq
        · intro p hp
          rw [Finset.mem_filter] at hp
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hp.1)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hL_step i]; exact hp.2⟩, rfl⟩
      by_cases hOddC : Odd (C.filter (fun p => crossesLeftRay p (f p))).card
      · exact ⟨L, by omega, hL_nodup, fun i => ⟨hAV (hL_memA i), hL_step i⟩,
          by rwa [← hC_card_eq]⟩
      · have hAC_card_lt : (A \ C).card < n := by
          have hsum := Finset.card_sdiff_add_card_eq_card hCA
          have hpos : 0 < C.card := Finset.card_pos.mpr hC_ne
          omega
        have hAC_sub : A \ C ⊆ V := (Finset.sdiff_subset).trans hAV
        have hAC_f : ∀ p ∈ A \ C, f p ∈ A \ C := by
          intro p hp
          rw [Finset.mem_sdiff] at hp ⊢
          refine ⟨hAf p hp.1, fun hmemC => hp.2 ?_⟩
          have := hC_g (f p) hmemC
          rwa [hgf p (hAV hp.1)] at this
        have hAC_g : ∀ p ∈ A \ C, g p ∈ A \ C := by
          intro p hp
          rw [Finset.mem_sdiff] at hp ⊢
          refine ⟨hAg p hp.1, fun hmemC => hp.2 ?_⟩
          have := hC_f (g p) hmemC
          rwa [hfg p (hAV hp.1)] at this
        have hSplit : (A.filter (fun p => crossesLeftRay p (f p))).card =
            (C.filter (fun p => crossesLeftRay p (f p))).card +
            ((A \ C).filter (fun p => crossesLeftRay p (f p))).card := by
          have hunion : A.filter (fun p => crossesLeftRay p (f p)) =
              C.filter (fun p => crossesLeftRay p (f p)) ∪
              (A \ C).filter (fun p => crossesLeftRay p (f p)) := by
            ext p
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨hpA, hcr⟩
              by_cases hpC : p ∈ C
              · exact Or.inl ⟨hpC, hcr⟩
              · exact Or.inr ⟨⟨hpA, hpC⟩, hcr⟩
            · rintro (⟨hpC, hcr⟩ | ⟨⟨hpA, _⟩, hcr⟩)
              · exact ⟨hCA hpC, hcr⟩
              · exact ⟨hpA, hcr⟩
          have hdisj : Disjoint
              (C.filter (fun p => crossesLeftRay p (f p)))
              ((A \ C).filter (fun p => crossesLeftRay p (f p))) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rw [Finset.mem_filter] at hp1 hp2
            exact (Finset.mem_sdiff.mp hp2.1).2 hp1.1
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hOddAC : Odd ((A \ C).filter (fun p => crossesLeftRay p (f p))).card := by
          have hEvenC : Even (C.filter (fun p => crossesLeftRay p (f p))).card :=
            Nat.not_odd_iff_even.mp hOddC
          rcases hOddA with ⟨a, ha⟩
          rcases hEvenC with ⟨c, hc⟩
          exact ⟨a - c, by omega⟩
        exact ih (A \ C).card hAC_card_lt (A \ C) rfl hAC_sub hAC_f hAC_g hOddAC
  -- Step 1: Build the finite set `S` of bricks whose center is within ℓ∞-distance ≤ 2 of `F₁`.
  have hS_exists : ∃ (B : ℕ) (S : Finset (ℤ × ℤ)),
      (∀ b ∈ S, -(B : ℤ) ≤ b.1 ∧ b.1 ≤ (B : ℤ)) ∧
      (∀ b : ℤ × ℤ, b ∈ S ↔
        ∃ z ∈ F₁, |z.re - ((2 * b.1 + b.2 % 2 + 1 : ℤ) : ℝ)| ≤ 2 ∧
          |z.im - ((b.2 : ℝ) + (1 : ℝ) / 2)| ≤ 2) := by
    classical
    obtain ⟨R, hR⟩ := hF₁.isBounded.subset_closedBall (0 : ℂ)
    set M : ℕ := Nat.ceil (max R 0)
    set B : ℕ := M + 4
    let P : ℤ × ℤ → Prop := fun b =>
      ∃ z ∈ F₁, |z.re - ((2 * b.1 + b.2 % 2 + 1 : ℤ) : ℝ)| ≤ 2 ∧
        |z.im - ((b.2 : ℝ) + (1 : ℝ) / 2)| ≤ 2
    refine ⟨B, ((Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.Icc (-(B : ℤ)) (B : ℤ))).filter P, ?_, ?_⟩
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
      exact hb.1.1
    · intro b
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨fun h => h.2, fun hP => ⟨?_, hP⟩⟩
      rcases hP with ⟨z, hzF₁, hre, him⟩
      have hz_norm : ‖z‖ ≤ (M : ℝ) := by
        have h1 : dist z 0 ≤ R := Metric.mem_closedBall.mp (hR hzF₁)
        rw [dist_zero_right] at h1
        exact h1.trans ((le_max_left R 0).trans (Nat.le_ceil (max R 0)))
      have hz_re : |z.re| ≤ (M : ℝ) := (Complex.abs_re_le_norm z).trans hz_norm
      have hz_im : |z.im| ≤ (M : ℝ) := (Complex.abs_im_le_norm z).trans hz_norm
      have hre' := abs_le.mp hre
      have him' := abs_le.mp him
      have hzre' := abs_le.mp hz_re
      have hzim' := abs_le.mp hz_im
      have hmod0 : (0 : ℤ) ≤ b.2 % 2 := Int.emod_nonneg b.2 (by norm_num)
      have hmod1 : b.2 % 2 ≤ 1 := by omega
      have hmod0R : (0 : ℝ) ≤ ((b.2 % 2 : ℤ) : ℝ) := by exact_mod_cast hmod0
      have hmod1R : ((b.2 % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hmod1
      have hcast_re : ((2 * b.1 + b.2 % 2 + 1 : ℤ) : ℝ) =
          2 * (b.1 : ℝ) + ((b.2 % 2 : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hcast_re] at hre'
      have hB_eq : (B : ℝ) = (M : ℝ) + 4 := by simp [B]
      have hb1_lo : -(B : ℝ) ≤ (b.1 : ℝ) := by linarith
      have hb1_hi : (b.1 : ℝ) ≤ (B : ℝ) := by linarith
      have hb2_lo : -(B : ℝ) ≤ (b.2 : ℝ) := by linarith
      have hb2_hi : (b.2 : ℝ) ≤ (B : ℝ) := by linarith
      exact ⟨⟨by exact_mod_cast hb1_lo, by exact_mod_cast hb1_hi⟩,
        ⟨by exact_mod_cast hb2_lo, by exact_mod_cast hb2_hi⟩⟩
  obtain ⟨B, S, hS_bound, hS⟩ := hS_exists
  have h0S : ((0 : ℤ), (0 : ℤ)) ∈ S := by
    rw [hS]
    refine ⟨⟨1, (1 : ℝ) / 2⟩, h0, ?_, ?_⟩ <;> norm_num
  -- Step 2: Directed boundary edges `dirEdge p q` with `S` on the left and `Sᶜ` on the right.
  let dirEdge : ℤ × ℤ → ℤ × ℤ → Prop := fun p q =>
    (q = (p.1 + 1, p.2) ∧
      ((p.1 - p.2 % 2) / 2, p.2) ∈ S ∧ ((p.1 - (p.2 - 1) % 2) / 2, p.2 - 1) ∉ S) ∨
    (q = (p.1 - 1, p.2) ∧
      ((p.1 - 1 - (p.2 - 1) % 2) / 2, p.2 - 1) ∈ S ∧ ((p.1 - 1 - p.2 % 2) / 2, p.2) ∉ S) ∨
    (q = (p.1, p.2 + 1) ∧ (p.1 + p.2) % 2 = 0 ∧
      ((p.1 - p.2 % 2) / 2 - 1, p.2) ∈ S ∧ ((p.1 - p.2 % 2) / 2, p.2) ∉ S) ∨
    (q = (p.1, p.2 - 1) ∧ (p.1 + p.2) % 2 = 1 ∧
      ((p.1 - (p.2 - 1) % 2) / 2, p.2 - 1) ∈ S ∧ ((p.1 - (p.2 - 1) % 2) / 2 - 1, p.2 - 1) ∉ S)
  let _ : DecidableRel dirEdge := fun p q => by
    dsimp only [dirEdge]
    infer_instance
  have hAdj_dir : ∀ p q, dirEdge p q → gridAdj p q := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; right; exact ⟨rfl, Or.inr rfl⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; right; exact ⟨rfl, Or.inl (by omega)⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; left; exact ⟨rfl, Or.inr rfl⟩
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; left; exact ⟨rfl, Or.inl (by omega)⟩
  have hNe_dir : ∀ p q, dirEdge p q → p ≠ q := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;>
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; omega
  have hOut_even : ∀ u v : ℤ, (u + v) % 2 = 0 → ∀ q,
      dirEdge (u, v) q ↔
        (q = (u + 1, v) ∧ ((u - v % 2) / 2, v) ∈ S ∧ ((u - (v - 1) % 2) / 2, v - 1) ∉ S) ∨
        (q = (u - 1, v) ∧ ((u - (v - 1) % 2) / 2, v - 1) ∈ S ∧ ((u - v % 2) / 2 - 1, v) ∉ S) ∨
        (q = (u, v + 1) ∧ ((u - v % 2) / 2 - 1, v) ∈ S ∧ ((u - v % 2) / 2, v) ∉ S) := by
    intro u v hpar q
    have hbot : (u - 1 - (v - 1) % 2) / 2 = (u - (v - 1) % 2) / 2 := by omega
    have hnw : (u - 1 - v % 2) / 2 = (u - v % 2) / 2 - 1 := by omega
    dsimp only [dirEdge]
    rw [hbot, hnw, hpar]
    simp
  have hIn_even : ∀ u v : ℤ, (u + v) % 2 = 0 → ∀ r,
      dirEdge r (u, v) ↔
        (r = (u + 1, v) ∧ ((u - (v - 1) % 2) / 2, v - 1) ∈ S ∧ ((u - v % 2) / 2, v) ∉ S) ∨
        (r = (u - 1, v) ∧ ((u - v % 2) / 2 - 1, v) ∈ S ∧ ((u - (v - 1) % 2) / 2, v - 1) ∉ S) ∨
        (r = (u, v + 1) ∧ ((u - v % 2) / 2, v) ∈ S ∧ ((u - v % 2) / 2 - 1, v) ∉ S) := by
    intro u v hpar r
    have hbot : (u - 1 - (v - 1) % 2) / 2 = (u - (v - 1) % 2) / 2 := by omega
    have hnw : (u - 1 - v % 2) / 2 = (u - v % 2) / 2 - 1 := by omega
    dsimp only [dirEdge]
    constructor
    · rcases r with ⟨r1, r2⟩
      rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, hp, _, _⟩ | ⟨h, _, h1, h2⟩)
      · rcases Prod.mk.inj h with ⟨h3, h4⟩
        have hr1 : r1 = u - 1 := by omega
        have hr2 : r2 = v := by omega
        rw [hr1, hr2] at h1 h2 ⊢
        rw [hnw] at h1; rw [hbot] at h2
        exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
      · rcases Prod.mk.inj h with ⟨h3, h4⟩
        have hr1 : r1 = u + 1 := by omega
        have hr2 : r2 = v := by omega
        rw [hr1, hr2] at h1 h2 ⊢
        rw [add_sub_cancel_right] at h1 h2
        exact Or.inl ⟨rfl, h1, h2⟩
      · rcases Prod.mk.inj h with ⟨h3, h4⟩; omega
      · rcases Prod.mk.inj h with ⟨h3, h4⟩
        have hr1 : r1 = u := by omega
        have hr2 : r2 = v + 1 := by omega
        rw [hr1, hr2] at h1 h2 ⊢
        rw [add_sub_cancel_right] at h1 h2
        exact Or.inr (Or.inr ⟨rfl, h1, h2⟩)
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · refine Or.inr (Or.inl ⟨Prod.ext (add_sub_cancel_right u 1).symm rfl, ?_, ?_⟩)
        · dsimp only; rwa [add_sub_cancel_right]
        · dsimp only; rwa [add_sub_cancel_right]
      · refine Or.inl ⟨Prod.ext (sub_add_cancel u 1).symm rfl, ?_, ?_⟩
        · dsimp only; rwa [hnw]
        · dsimp only; rwa [hbot]
      · refine Or.inr (Or.inr (Or.inr ⟨Prod.ext rfl (add_sub_cancel_right v 1).symm, by omega, ?_, ?_⟩))
        · dsimp only; rwa [add_sub_cancel_right]
        · dsimp only; rwa [add_sub_cancel_right]
  have hOut_odd : ∀ u v : ℤ, (u + v) % 2 = 1 → ∀ q,
      dirEdge (u, v) q ↔
        (q = (u + 1, v) ∧ ((u - v % 2) / 2, v) ∈ S ∧ ((u - (v - 1) % 2) / 2, v - 1) ∉ S) ∨
        (q = (u - 1, v) ∧ ((u - (v - 1) % 2) / 2 - 1, v - 1) ∈ S ∧ ((u - v % 2) / 2, v) ∉ S) ∨
        (q = (u, v - 1) ∧ ((u - (v - 1) % 2) / 2, v - 1) ∈ S ∧ ((u - (v - 1) % 2) / 2 - 1, v - 1) ∉ S) := by
    intro u v hpar q
    have htop : (u - 1 - v % 2) / 2 = (u - v % 2) / 2 := by omega
    have hsw : (u - 1 - (v - 1) % 2) / 2 = (u - (v - 1) % 2) / 2 - 1 := by omega
    dsimp only [dirEdge]
    rw [htop, hsw, hpar]
    simp
  have hIn_odd : ∀ u v : ℤ, (u + v) % 2 = 1 → ∀ r,
      dirEdge r (u, v) ↔
        (r = (u + 1, v) ∧ ((u - (v - 1) % 2) / 2, v - 1) ∈ S ∧ ((u - v % 2) / 2, v) ∉ S) ∨
        (r = (u - 1, v) ∧ ((u - v % 2) / 2, v) ∈ S ∧ ((u - (v - 1) % 2) / 2 - 1, v - 1) ∉ S) ∨
        (r = (u, v - 1) ∧ ((u - (v - 1) % 2) / 2 - 1, v - 1) ∈ S ∧ ((u - (v - 1) % 2) / 2, v - 1) ∉ S) := by
    intro u v hpar r
    have htop : (u - 1 - v % 2) / 2 = (u - v % 2) / 2 := by omega
    have hsw : (u - 1 - (v - 1) % 2) / 2 = (u - (v - 1) % 2) / 2 - 1 := by omega
    dsimp only [dirEdge]
    constructor
    · rcases r with ⟨r1, r2⟩
      rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, _, h1, h2⟩ | ⟨h, hp, _, _⟩)
      · rcases Prod.mk.inj h with ⟨h3, h4⟩
        have hr1 : r1 = u - 1 := by omega
        have hr2 : r2 = v := by omega
        rw [hr1, hr2] at h1 h2 ⊢
        rw [htop] at h1; rw [hsw] at h2
        exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
      · rcases Prod.mk.inj h with ⟨h3, h4⟩
        have hr1 : r1 = u + 1 := by omega
        have hr2 : r2 = v := by omega
        rw [hr1, hr2] at h1 h2 ⊢
        rw [add_sub_cancel_right] at h1 h2
        exact Or.inl ⟨rfl, h1, h2⟩
      · rcases Prod.mk.inj h with ⟨h3, h4⟩
        have hr1 : r1 = u := by omega
        have hr2 : r2 = v - 1 := by omega
        rw [hr1, hr2] at h1 h2 ⊢
        exact Or.inr (Or.inr ⟨rfl, h1, h2⟩)
      · rcases Prod.mk.inj h with ⟨h3, h4⟩; omega
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · refine Or.inr (Or.inl ⟨Prod.ext (add_sub_cancel_right u 1).symm rfl, ?_, ?_⟩)
        · dsimp only; rwa [add_sub_cancel_right]
        · dsimp only; rwa [add_sub_cancel_right]
      · refine Or.inl ⟨Prod.ext (sub_add_cancel u 1).symm rfl, ?_, ?_⟩
        · dsimp only; rwa [htop]
        · dsimp only; rwa [hsw]
      · exact Or.inr (Or.inr (Or.inl ⟨Prod.ext rfl (sub_add_cancel v 1).symm, by omega, h1, h2⟩))
  have hNoRev_dir : ∀ p q, dirEdge p q → ¬ dirEdge q p := by
    rintro ⟨u, v⟩ q h1 h2
    have hmod : (u + v) % 2 = 0 ∨ (u + v) % 2 = 1 := by omega
    rcases hmod with hpar | hpar
    · rw [hOut_even u v hpar] at h1
      rw [hIn_even u v hpar] at h2
      rcases h1 with ⟨rfl, ha, hc⟩ | ⟨rfl, hc, hb⟩ | ⟨rfl, hb, ha⟩ <;>
        rcases h2 with ⟨h', hc', ha'⟩ | ⟨h', hb', hc'⟩ | ⟨h', ha', hb'⟩ <;>
        first | exact hc hc' | exact hb hb' | exact ha ha' | exact hc' hc | exact hb' hb |
          exact ha' ha | (rcases Prod.mk.inj h' with ⟨h3, h4⟩; omega)
    · rw [hOut_odd u v hpar] at h1
      rw [hIn_odd u v hpar] at h2
      rcases h1 with ⟨rfl, ha, hc⟩ | ⟨rfl, hb, ha⟩ | ⟨rfl, hc, hb⟩ <;>
        rcases h2 with ⟨h', hc', ha'⟩ | ⟨h', ha', hb'⟩ | ⟨h', hb', hc'⟩ <;>
        first | exact hc hc' | exact hb hb' | exact ha ha' | exact hc' hc | exact hb' hb |
          exact ha' ha | (rcases Prod.mk.inj h' with ⟨h3, h4⟩; omega)
  have hUniqR : ∀ p q₁ q₂, dirEdge p q₁ → dirEdge p q₂ → q₁ = q₂ := by
    rintro ⟨u, v⟩ q₁ q₂ h1 h2
    have hmod : (u + v) % 2 = 0 ∨ (u + v) % 2 = 1 := by omega
    rcases hmod with hpar | hpar
    · rw [hOut_even u v hpar] at h1 h2
      rcases h1 with ⟨rfl, ha, hc⟩ | ⟨rfl, hc, hb⟩ | ⟨rfl, hb, ha⟩ <;>
        rcases h2 with ⟨rfl, ha', hc'⟩ | ⟨rfl, hc', hb'⟩ | ⟨rfl, hb', ha'⟩ <;>
        first | rfl | exact False.elim (hc hc') | exact False.elim (hb hb') |
          exact False.elim (ha ha') | exact False.elim (hc' hc) | exact False.elim (hb' hb) |
          exact False.elim (ha' ha)
    · rw [hOut_odd u v hpar] at h1 h2
      rcases h1 with ⟨rfl, ha, hc⟩ | ⟨rfl, hb, ha⟩ | ⟨rfl, hc, hb⟩ <;>
        rcases h2 with ⟨rfl, ha', hc'⟩ | ⟨rfl, hb', ha'⟩ | ⟨rfl, hc', hb'⟩ <;>
        first | rfl | exact False.elim (hc hc') | exact False.elim (hb hb') |
          exact False.elim (ha ha') | exact False.elim (hc' hc) | exact False.elim (hb' hb) |
          exact False.elim (ha' ha)
  have hUniqL : ∀ p₁ p₂ q, dirEdge p₁ q → dirEdge p₂ q → p₁ = p₂ := by
    rintro p₁ p₂ ⟨u, v⟩ h1 h2
    have hmod : (u + v) % 2 = 0 ∨ (u + v) % 2 = 1 := by omega
    rcases hmod with hpar | hpar
    · rw [hIn_even u v hpar] at h1 h2
      rcases h1 with ⟨rfl, hc, ha⟩ | ⟨rfl, hb, hc⟩ | ⟨rfl, ha, hb⟩ <;>
        rcases h2 with ⟨rfl, hc', ha'⟩ | ⟨rfl, hb', hc'⟩ | ⟨rfl, ha', hb'⟩ <;>
        first | rfl | exact False.elim (hc hc') | exact False.elim (hb hb') |
          exact False.elim (ha ha') | exact False.elim (hc' hc) | exact False.elim (hb' hb) |
          exact False.elim (ha' ha)
    · rw [hIn_odd u v hpar] at h1 h2
      rcases h1 with ⟨rfl, hc, ha⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, hb, hc⟩ <;>
        rcases h2 with ⟨rfl, hc', ha'⟩ | ⟨rfl, ha', hb'⟩ | ⟨rfl, hb', hc'⟩ <;>
        first | rfl | exact False.elim (hc hc') | exact False.elim (hb hb') |
          exact False.elim (ha ha') | exact False.elim (hc' hc) | exact False.elim (hb' hb) |
          exact False.elim (ha' ha)
  have hInOut : ∀ p, (∃ q, dirEdge p q) ↔ (∃ r, dirEdge r p) := by
    rintro ⟨u, v⟩
    have hmod : (u + v) % 2 = 0 ∨ (u + v) % 2 = 1 := by omega
    rcases hmod with hpar | hpar
    · simp only [hOut_even u v hpar, hIn_even u v hpar]
      by_cases hA : ((u - v % 2) / 2, v) ∈ S <;>
        by_cases hB : ((u - v % 2) / 2 - 1, v) ∈ S <;>
        by_cases hC : ((u - (v - 1) % 2) / 2, v - 1) ∈ S <;>
        simp [hA, hB, hC]
    · simp only [hOut_odd u v hpar, hIn_odd u v hpar]
      by_cases hA : ((u - v % 2) / 2, v) ∈ S <;>
        by_cases hB : ((u - (v - 1) % 2) / 2 - 1, v - 1) ∈ S <;>
        by_cases hC : ((u - (v - 1) % 2) / 2, v - 1) ∈ S <;>
        simp [hA, hB, hC]
  -- Step 3: Build the finite set `V` of boundary vertices and the bijection `nextStep` / `prevStep`.
  let nextStep : ℤ × ℤ → ℤ × ℤ := fun p =>
    if dirEdge p (p.1 + 1, p.2) then (p.1 + 1, p.2)
    else if dirEdge p (p.1 - 1, p.2) then (p.1 - 1, p.2)
    else if dirEdge p (p.1, p.2 + 1) then (p.1, p.2 + 1)
    else if dirEdge p (p.1, p.2 - 1) then (p.1, p.2 - 1)
    else p
  let prevStep : ℤ × ℤ → ℤ × ℤ := fun p =>
    if dirEdge (p.1 - 1, p.2) p then (p.1 - 1, p.2)
    else if dirEdge (p.1 + 1, p.2) p then (p.1 + 1, p.2)
    else if dirEdge (p.1, p.2 - 1) p then (p.1, p.2 - 1)
    else if dirEdge (p.1, p.2 + 1) p then (p.1, p.2 + 1)
    else p
  have hNext_eq : ∀ p q, dirEdge p q → nextStep p = q := by
    intro p q hpq
    dsimp only [nextStep]
    rcases hpq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hp, h1, h2⟩ | ⟨rfl, hp, h1, h2⟩
    · exact if_pos (Or.inl ⟨rfl, h1, h2⟩)
    · have hself : dirEdge p (p.1 - 1, p.2) := Or.inr (Or.inl ⟨rfl, h1, h2⟩)
      split_ifs with hE
      · exact hUniqR p _ _ hE hself
      · rfl
    · have hself : dirEdge p (p.1, p.2 + 1) := Or.inr (Or.inr (Or.inl ⟨rfl, hp, h1, h2⟩))
      split_ifs with hE hW
      · exact hUniqR p _ _ hE hself
      · exact hUniqR p _ _ hW hself
      · rfl
    · have hself : dirEdge p (p.1, p.2 - 1) := Or.inr (Or.inr (Or.inr ⟨rfl, hp, h1, h2⟩))
      split_ifs with hE hW hN
      · exact hUniqR p _ _ hE hself
      · exact hUniqR p _ _ hW hself
      · exact hUniqR p _ _ hN hself
      · rfl
  have hPrev_eq : ∀ r p, dirEdge r p → prevStep p = r := by
    rintro ⟨r1, r2⟩ ⟨u, v⟩ hrp
    dsimp only [prevStep]
    have hcase : (r1, r2) = (u - 1, v) ∨ (r1, r2) = (u + 1, v) ∨
        (r1, r2) = (u, v - 1) ∨ (r1, r2) = (u, v + 1) := by
      rcases hrp with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; left; exact Prod.ext (by omega) (by omega)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; right; left; exact Prod.ext (by omega) (by omega)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; right; right; left; exact Prod.ext (by omega) (by omega)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩; right; right; right; exact Prod.ext (by omega) (by omega)
    rcases hcase with heq | heq | heq | heq
    · rw [heq] at hrp ⊢
      exact if_pos hrp
    · rw [heq] at hrp ⊢
      split_ifs with h1
      · exact hUniqL _ _ _ h1 hrp
      · rfl
    · rw [heq] at hrp ⊢
      split_ifs with h1 h2
      · exact hUniqL _ _ _ h1 hrp
      · exact hUniqL _ _ _ h2 hrp
      · rfl
    · rw [heq] at hrp ⊢
      split_ifs with h1 h2 h3
      · exact hUniqL _ _ _ h1 hrp
      · exact hUniqL _ _ _ h2 hrp
      · exact hUniqL _ _ _ h3 hrp
      · rfl
  let V_bound : Finset (ℤ × ℤ) :=
    S.biUnion (fun b => (Finset.Icc (2 * b.1) (2 * b.1 + 3)) ×ˢ (Finset.Icc b.2 (b.2 + 1)))
  let V : Finset (ℤ × ℤ) := V_bound.filter (fun p => dirEdge p (nextStep p))
  have hMemV : ∀ p, p ∈ V ↔ ∃ q, dirEdge p q := by
    intro p
    constructor
    · intro hp
      exact ⟨nextStep p, (Finset.mem_filter.mp hp).2⟩
    · rintro ⟨q, hpq⟩
      rw [Finset.mem_filter]
      refine ⟨?_, by rw [hNext_eq p q hpq]; exact hpq⟩
      rw [Finset.mem_biUnion]
      rcases hpq with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, hp, h1, _⟩ | ⟨_, hp, h1, _⟩
      · exact ⟨_, h1, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩⟩
      · exact ⟨_, h1, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩⟩
      · exact ⟨_, h1, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩⟩
      · exact ⟨_, h1, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩⟩
  have hV_dir : ∀ p ∈ V, dirEdge p (nextStep p) := fun p hp => (Finset.mem_filter.mp hp).2
  have hV_next : ∀ p ∈ V, nextStep p ∈ V := fun p hp => by
    rw [hMemV, hInOut]; exact ⟨p, hV_dir p hp⟩
  have hV_prev : ∀ p ∈ V, prevStep p ∈ V := fun p hp => by
    obtain ⟨r, hrp⟩ := (hInOut p).mp ((hMemV p).mp hp)
    rw [hPrev_eq r p hrp, hMemV]; exact ⟨p, hrp⟩
  have hV_pn : ∀ p ∈ V, prevStep (nextStep p) = p := fun p hp => hPrev_eq p (nextStep p) (hV_dir p hp)
  have hV_np : ∀ p ∈ V, nextStep (prevStep p) = p := fun p hp => by
    obtain ⟨r, hrp⟩ := (hInOut p).mp ((hMemV p).mp hp)
    rw [hPrev_eq r p hrp]; exact hNext_eq r p hrp
  -- Step 4: Every directed boundary segment is disjoint from `F₁ ∪ F₂`.
  have hEdge_disj : ∀ p q, dirEdge p q → Disjoint (gridSegC p q) (F₁ ∪ F₂) := by
    intro p q hpq
    have hbricks : ∃ b₁ b₂ : ℤ × ℤ, b₁ ∈ S ∧ b₂ ∉ S ∧
        (∀ z ∈ gridSegC p q,
          |z.re - ((2 * b₁.1 + b₁.2 % 2 + 1 : ℤ) : ℝ)| ≤ 1 ∧
          |z.im - ((b₁.2 : ℝ) + (1 : ℝ) / 2)| ≤ (1 : ℝ) / 2) ∧
        (∀ z ∈ gridSegC p q,
          |z.re - ((2 * b₂.1 + b₂.2 % 2 + 1 : ℤ) : ℝ)| ≤ 1 ∧
          |z.im - ((b₂.2 : ℝ) + (1 : ℝ) / 2)| ≤ (1 : ℝ) / 2) := by
      rcases hpq with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, hp, h1, h2⟩ | ⟨rfl, hp, h1, h2⟩
      · exact ⟨_, _, h1, h2, hSeg_in_brick _ _ _ (by dsimp only; omega), hSeg_in_brick _ _ _ (by dsimp only; omega)⟩
      · exact ⟨_, _, h1, h2, hSeg_in_brick _ _ _ (by dsimp only; omega), hSeg_in_brick _ _ _ (by dsimp only; omega)⟩
      · exact ⟨_, _, h1, h2, hSeg_in_brick _ _ _ (by dsimp only; omega), hSeg_in_brick _ _ _ (by dsimp only; omega)⟩
      · exact ⟨_, _, h1, h2, hSeg_in_brick _ _ _ (by dsimp only; omega), hSeg_in_brick _ _ _ (by dsimp only; omega)⟩
    obtain ⟨b₁, b₂, hb₁S, hb₂S, h1, h2⟩ := hbricks
    rw [Set.disjoint_left]
    rintro z hzSeg (hzF₁ | hzF₂)
    · obtain ⟨hre₂, him₂⟩ := h2 z hzSeg
      exact hb₂S ((hS b₂).mpr ⟨z, hzF₁, by linarith, by linarith⟩)
    · obtain ⟨hre₁, him₁⟩ := h1 z hzSeg
      obtain ⟨w, hwF₁, hwre, hwim⟩ := (hS b₁).mp hb₁S
      have hre_diff : |(w - z).re| ≤ 3 := by
        have h1' := abs_le.mp hwre
        have h2' := abs_le.mp hre₁
        rw [Complex.sub_re, abs_le]; constructor <;> linarith
      have him_diff : |(w - z).im| ≤ 3 := by
        have h1' := abs_le.mp hwim
        have h2' := abs_le.mp him₁
        rw [Complex.sub_im, abs_le]; constructor <;> linarith
      have hnorm_sq : ‖w - z‖ ^ 2 ≤ 18 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hr2 : (w - z).re * (w - z).re ≤ 9 := by have := abs_le.mp hre_diff; nlinarith
        have hi2 : (w - z).im * (w - z).im ≤ 9 := by have := abs_le.mp him_diff; nlinarith
        linarith
      have hd := hdist w hwF₁ z hzF₂
      nlinarith
  -- Step 5: Total number of left-ray crossings in `V` is odd.
  set N : ℕ := B + 2
  let fBool : ℕ → Bool := fun m => decide (((-(N : ℤ) + (m : ℤ), (0 : ℤ)) : ℤ × ℤ) ∈ S)
  let K_set : Finset ℕ := (Finset.range N).filter (fun m => fBool m ≠ fBool (m + 1))
  have hOddK : Odd K_set.card := by
    rw [hFlips_odd N fBool]
    have hleft : ((-(N : ℤ), (0 : ℤ)) : ℤ × ℤ) ∉ S := fun hmem => by
      have hb := (hS_bound _ hmem).1; omega
    have hf0 : fBool 0 = false := by simp [fBool, hleft]
    have hfN : fBool N = true := by simp [fBool, h0S]
    rw [hf0, hfN]; decide
  have hOddV : Odd (V.filter (fun p => crossesLeftRay p (nextStep p))).card := by
    suffices hcardEq : K_set.card = (V.filter (fun p => crossesLeftRay p (nextStep p))).card by
      rwa [← hcardEq]
    refine Finset.card_bij
      (fun m _ => if (-(N : ℤ) + (m : ℤ), (0 : ℤ)) ∈ S
        then (2 * (-(N : ℤ) + (m : ℤ) + 1), (0 : ℤ))
        else (2 * (-(N : ℤ) + (m : ℤ) + 1), (1 : ℤ)))
      ?_ ?_ ?_
    · intro m hm
      simp only [K_set, Finset.mem_filter, Finset.mem_range, fBool] at hm
      rcases hm with ⟨hmN, hne⟩
      set k : ℤ := -(N : ℤ) + (m : ℤ) + 1
      have hkm1 : -(N : ℤ) + (m : ℤ) = k - 1 := by omega
      have hkp0 : -(N : ℤ) + ((m + 1 : ℕ) : ℤ) = k := by push_cast; omega
      rw [hkm1, hkp0] at hne
      rw [hkm1]
      by_cases hmem : (k - 1, (0 : ℤ)) ∈ S
      · have hnot : (k, (0 : ℤ)) ∉ S := fun hmem' => by simp [hmem, hmem'] at hne
        rw [if_pos hmem, Finset.mem_filter]
        have hdir : dirEdge (2 * k, 0) (2 * k, 1) := by
          refine Or.inr (Or.inr (Or.inl ⟨rfl, by omega, ?_, ?_⟩))
          · rwa [show (k - 1, (0 : ℤ)) = (((2 * k, (0 : ℤ)).1 - (2 * k, (0 : ℤ)).2 % 2) / 2 - 1, (2 * k, (0 : ℤ)).2) from
              Prod.ext (by dsimp only; omega) rfl] at hmem
          · rwa [show (k, (0 : ℤ)) = (((2 * k, (0 : ℤ)).1 - (2 * k, (0 : ℤ)).2 % 2) / 2, (2 * k, (0 : ℤ)).2) from
              Prod.ext (by dsimp only; omega) rfl] at hnot
        refine ⟨(hMemV _).mpr ⟨_, hdir⟩, ?_⟩
        rw [hNext_eq _ _ hdir]
        exact ⟨rfl, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · have hmem' : (k, (0 : ℤ)) ∈ S := by
          by_contra hnot'; simp [hmem, hnot'] at hne
        rw [if_neg hmem, Finset.mem_filter]
        have hdir : dirEdge (2 * k, 1) (2 * k, 0) := by
          refine Or.inr (Or.inr (Or.inr ⟨rfl, by omega, ?_, ?_⟩))
          · rwa [show (k, (0 : ℤ)) = (((2 * k, (1 : ℤ)).1 - ((2 * k, (1 : ℤ)).2 - 1) % 2) / 2, (2 * k, (1 : ℤ)).2 - 1) from
              Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at hmem'
          · rwa [show (k - 1, (0 : ℤ)) = (((2 * k, (1 : ℤ)).1 - ((2 * k, (1 : ℤ)).2 - 1) % 2) / 2 - 1, (2 * k, (1 : ℤ)).2 - 1) from
              Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at hmem
        refine ⟨(hMemV _).mpr ⟨_, hdir⟩, ?_⟩
        rw [hNext_eq _ _ hdir]
        exact ⟨rfl, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · intro m₁ _ m₂ _ heq
      have hfst := congrArg Prod.fst heq
      split_ifs at hfst <;> dsimp only at hfst <;> omega
    · intro ⟨u, v⟩ hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpV, hcross⟩
      have hdir := hV_dir (u, v) hpV
      rcases hcross with ⟨hxeq, hxlt, ⟨rfl, hq2⟩ | ⟨rfl, hq2⟩⟩
      · rcases hdir with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, hpar, h1, h2⟩ | ⟨he, _, _, _⟩
        · rw [he] at hxeq; dsimp only at hxeq; omega
        · rw [he] at hxeq; dsimp only at hxeq; omega
        · set k : ℤ := u / 2
          have h1' : (k - 1, (0 : ℤ)) ∈ S := by
            rwa [show (((u, (0 : ℤ)).1 - (u, (0 : ℤ)).2 % 2) / 2 - 1, (u, (0 : ℤ)).2) = (k - 1, (0 : ℤ)) from
              Prod.ext (by dsimp only; omega) rfl] at h1
          have h2' : (k, (0 : ℤ)) ∉ S := by
            rwa [show (((u, (0 : ℤ)).1 - (u, (0 : ℤ)).2 % 2) / 2, (u, (0 : ℤ)).2) = (k, (0 : ℤ)) from
              Prod.ext (by dsimp only; omega) rfl] at h2
          have hk_lb : -(B : ℤ) ≤ k - 1 := (hS_bound _ h1').1
          have hm_nonneg : 0 ≤ k - 1 + (N : ℤ) := by omega
          set m : ℕ := Int.toNat (k - 1 + (N : ℤ))
          have hm_cast : (m : ℤ) = k - 1 + (N : ℤ) := Int.toNat_of_nonneg hm_nonneg
          refine ⟨m, ?_, ?_⟩
          · simp only [K_set, Finset.mem_filter, Finset.mem_range, fBool]
            refine ⟨by omega, ?_⟩
            have ha : -(N : ℤ) + (m : ℤ) = k - 1 := by omega
            have hb : -(N : ℤ) + ((m + 1 : ℕ) : ℤ) = k := by push_cast; omega
            rw [ha, hb]; simp [h1', h2']
          · have ha : -(N : ℤ) + (m : ℤ) = k - 1 := by omega
            rw [ha, if_pos h1']
            exact Prod.ext (by omega) rfl
        · rw [he] at hq2; dsimp only at hq2; omega
      · rcases hdir with ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _, _⟩ | ⟨he, hpar, h1, h2⟩
        · rw [he] at hxeq; dsimp only at hxeq; omega
        · rw [he] at hxeq; dsimp only at hxeq; omega
        · rw [he] at hq2; dsimp only at hq2; omega
        · set k : ℤ := u / 2
          have h1' : (k, (0 : ℤ)) ∈ S := by
            rwa [show (((u, (1 : ℤ)).1 - ((u, (1 : ℤ)).2 - 1) % 2) / 2, (u, (1 : ℤ)).2 - 1) = (k, (0 : ℤ)) from
              Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at h1
          have h2' : (k - 1, (0 : ℤ)) ∉ S := by
            rwa [show (((u, (1 : ℤ)).1 - ((u, (1 : ℤ)).2 - 1) % 2) / 2 - 1, (u, (1 : ℤ)).2 - 1) = (k - 1, (0 : ℤ)) from
              Prod.ext (by dsimp only; omega) (by dsimp only; omega)] at h2
          have hk_lb : -(B : ℤ) ≤ k := (hS_bound _ h1').1
          have hm_nonneg : 0 ≤ k - 1 + (N : ℤ) := by omega
          set m : ℕ := Int.toNat (k - 1 + (N : ℤ))
          have hm_cast : (m : ℤ) = k - 1 + (N : ℤ) := Int.toNat_of_nonneg hm_nonneg
          refine ⟨m, ?_, ?_⟩
          · simp only [K_set, Finset.mem_filter, Finset.mem_range, fBool]
            refine ⟨by omega, ?_⟩
            have ha : -(N : ℤ) + (m : ℤ) = k - 1 := by omega
            have hb : -(N : ℤ) + ((m + 1 : ℕ) : ℤ) = k := by push_cast; omega
            rw [ha, hb]; simp [h1', h2']
          · have ha : -(N : ℤ) + (m : ℤ) = k - 1 := by omega
            rw [ha, if_neg h2']
            exact Prod.ext (by omega) rfl
  -- Step 6: Extract the desired cycle!
  obtain ⟨L, hLen, hNodup, hSteps, hOddL⟩ :=
    hExtractGen V nextStep prevStep hV_next hV_prev hV_pn hV_np
      (fun p hp => (hNe_dir p _ (hV_dir p hp)).symm)
      (fun p hp h2 => by
        have hd := hV_dir _ (hV_next p hp)
        rw [h2] at hd
        exact hNoRev_dir p _ (hV_dir p hp) hd)
      hOddV
  refine ⟨L, hLen, hNodup, ?_, ?_, hOddL⟩
  · intro i
    obtain ⟨hiV, hiStep⟩ := hSteps i
    rw [hiStep]
    exact hAdj_dir _ _ (hV_dir _ hiV)
  · rw [gridCycleTrace, Set.disjoint_iUnion_left]
    intro i
    obtain ⟨hiV, hiStep⟩ := hSteps i
    rw [hiStep]
    exact hEdge_disj _ _ (hV_dir _ hiV)

/--
Helper 2 (Parameterizing a Simple Grid Cycle as a Jordan Curve in `ℂ`):
Any simple grid cycle `L` of length ≥ 3 is the range of a continuous injective map `Circle → ℂ`.

Proof blueprint:
1. Build a continuous `L.length`-periodic piecewise-linear map `g : ℝ → ℂ` sending
   `k + r` (`k : ℤ`, `r ∈ [0, 1)`) to `(1 - r) * gridToC (L[k % n]) + r * gridToC (L[(k+1) % n])`.
2. Lift `g` to `AddCircle (L.length : ℝ) → ℂ` via `QuotientAddGroup.lift` (or compose via
   `Complex.arg` / `AddCircle (2 * π) ≃ₜ Circle`) to obtain continuous `γ : Circle → ℂ`.
3. Range equals `gridCycleTrace L` directly by definition.
4. Injectivity: for `r, r' ∈ [0, 1)`, if `(1 - r) * p + r * q = (1 - r') * p' + r' * q'`
   for grid edges `(p, q)` and `(p', q')`:
   - If `r = 0` and `r' = 0`: `p = p'`, so indices match by `L.Nodup`.
   - If `r = 0` and `r' ∈ (0, 1)`: LHS has both integer coordinates, while RHS has one
     non-integer coordinate (contradiction).
   - If `r, r' ∈ (0, 1)`: the unique non-integer coordinate determines `{p, q} = {p', q'}` via
     floor/ceil; since `L.Nodup` and `3 ≤ L.length`, the same unordered edge cannot appear at
     two distinct indices, so indices match and `r = r'`.
-/
lemma gridCycle_isJordanCurve
    (L : List (ℤ × ℤ)) (hLen : 3 ≤ L.length) (hNodup : L.Nodup)
    (hAdj : ∀ i : Fin L.length, gridAdj (L.get i) (L.get (nextIdx i))) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Set.range γ = gridCycleTrace L := by
  set n : ℕ := L.length
  have hn0 : 0 < n := by omega
  let T : ℝ := (n : ℝ)
  have hT_pos : 0 < T := Nat.cast_pos.mpr hn0
  have : Fact (0 < T) := ⟨hT_pos⟩
  have hT_ne : T ≠ 0 := hT_pos.ne'
  let v : Fin n → ℂ := fun i => gridToC (L.get i)
  let clamp01 : ℝ → ℝ := fun t => max 0 (min 1 t)
  let f : ℝ → ℂ := fun x =>
    v ⟨0, hn0⟩ + ∑ i : Fin n, (clamp01 (x - (i.1 : ℝ)) : ℂ) * (v (nextIdx i) - v i)
  have hclamp_cont : Continuous clamp01 :=
    continuous_const.max (continuous_const.min continuous_id)
  have hf_cont : Continuous f := by
    refine continuous_const.add (continuous_finsetSum _ fun i _ => ?_)
    exact (Complex.continuous_ofReal.comp
      (hclamp_cont.comp (continuous_id.sub continuous_const))).mul continuous_const
  have hnext_inj : Function.Injective (nextIdx (n := n)) := by
    intro i j hij
    have hval : (i.1 + 1) % n = (j.1 + 1) % n := congrArg Fin.val hij
    have hi := i.2
    have hj := j.2
    apply Fin.ext
    by_cases hi1 : i.1 + 1 < n <;> by_cases hj1 : j.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
    · have hj_eq : j.1 + 1 = n := by omega
      rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hval; omega
    · have hi_eq : i.1 + 1 = n := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
    · omega
  have hnext_bij : Function.Bijective (nextIdx (n := n)) :=
    Finite.injective_iff_bijective.mp hnext_inj
  have hsum_zero : ∑ i : Fin n, (v (nextIdx i) - v i) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_bijective (nextIdx (n := n)) hnext_bij _ _ (fun _ => rfl),
      sub_self]
  have hf_zero : f 0 = v ⟨0, hn0⟩ := by
    change v ⟨0, hn0⟩ + ∑ i : Fin n, (clamp01 (0 - (i.1 : ℝ)) : ℂ) * (v (nextIdx i) - v i) = _
    have hterm : ∀ i : Fin n, clamp01 (0 - (i.1 : ℝ)) = 0 := by
      intro i
      have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
      have hle0 : min 1 (0 - (i.1 : ℝ)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
      exact max_eq_left hle0
    simp_rw [hterm]
    simp
  have hf_end : f 0 = f T := by
    rw [hf_zero]
    change v ⟨0, hn0⟩ = v ⟨0, hn0⟩ + ∑ i : Fin n, (clamp01 (T - (i.1 : ℝ)) : ℂ) * (v (nextIdx i) - v i)
    have hterm : ∀ i : Fin n, clamp01 (T - (i.1 : ℝ)) = 1 := by
      intro i
      have hi : (i.1 : ℝ) + 1 ≤ T := by
        change (i.1 : ℝ) + 1 ≤ (n : ℝ)
        exact_mod_cast i.2
      have hge1 : 1 ≤ T - (i.1 : ℝ) := by linarith
      simp [clamp01, min_eq_left hge1]
    simp [hterm, hsum_zero]
  have hprefix : ∀ (m : ℕ) (hm : m < n),
      v ⟨0, hn0⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), (v (nextIdx i) - v i) =
        v ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      have hsplit : Finset.univ.filter (fun i : Fin n => i.1 < m + 1) =
          insert ⟨m, hm'⟩ (Finset.univ.filter (fun i : Fin n => i.1 < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm'⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.1 < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hnext_m : nextIdx ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
        apply Fin.ext
        simp [nextIdx, Nat.mod_eq_of_lt hm]
      rw [hnext_m]
      have := ih hm'
      linear_combination this
  have hf_seg : ∀ (k : Fin n) (x : ℝ), (k.1 : ℝ) ≤ x → x ≤ (k.1 : ℝ) + 1 →
      f x = ((1 - (x - (k.1 : ℝ)) : ℝ) : ℂ) * v k + ((x - (k.1 : ℝ) : ℝ) : ℂ) * v (nextIdx k) := by
    intro k x hkx1 hkx2
    let r : ℝ := x - (k.1 : ℝ)
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r ≤ 1 := by linarith
    have hsum_eq : ∑ i : Fin n, (clamp01 (x - (i.1 : ℝ)) : ℂ) * (v (nextIdx i) - v i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), (v (nextIdx i) - v i)) +
          (r : ℂ) * (v (nextIdx k) - v k) := by
      have hpart : ∀ i : Fin n,
          (clamp01 (x - (i.1 : ℝ)) : ℂ) * (v (nextIdx i) - v i) =
            (if i.1 < k.1 then (v (nextIdx i) - v i) else 0) +
            (if i = k then (r : ℂ) * (v (nextIdx k) - v k) else 0) := by
        intro i
        by_cases hlt : i.1 < k.1
        · have hne : i ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
          have hi1 : (i.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
          have hcl : clamp01 (x - (i.1 : ℝ)) = 1 := by
            simp only [clamp01]
            rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          simp [hlt, hne, hcl]
        · by_cases heq : i = k
          · subst heq
            have hcl : clamp01 (x - (i.1 : ℝ)) = r := by
              simp only [clamp01, r]
              rw [min_eq_right hr1, max_eq_right hr0]
            simp [hcl]
          · have hgt : k.1 + 1 ≤ i.1 := by
              have : i.1 ≠ k.1 := fun h => heq (Fin.ext h)
              omega
            have hgtR : (k.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
            have hcl : clamp01 (x - (i.1 : ℝ)) = 0 := by
              simp only [clamp01]
              have hle0 : min 1 (x - (i.1 : ℝ)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
              rw [max_eq_left hle0]
            simp [hlt, heq, hcl]
      simp_rw [hpart]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    have hp := hprefix k.1 k.2
    have hk_eta : (⟨k.1, k.2⟩ : Fin n) = k := Fin.eta k k.2
    rw [hk_eta] at hp
    change v ⟨0, hn0⟩ + ∑ i : Fin n, (clamp01 (x - (i.1 : ℝ)) : ℂ) * (v (nextIdx i) - v i) = _
    rw [hsum_eq, ← add_assoc, hp]
    push_cast [r]
    ring
  -- 1D arithmetic helpers for injectivity
  have no_int_in_Ioo : ∀ (c : ℤ) (t : ℝ), 0 < t → t < 1 → (c : ℝ) ≠ t := by
    intro c t h0 h1 hc
    rcases le_or_gt c 0 with h | h
    · have : (c : ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
      linarith
  have int_eq_zero_of_Ioo : ∀ (c : ℤ), (-1 : ℝ) < (c : ℝ) → (c : ℝ) < 1 → c = 0 := by
    intro c h1 h2
    have h1' : (-1 : ℤ) < c := by exact_mod_cast h1
    have h2' : c < (1 : ℤ) := by exact_mod_cast h2
    omega
  have seg1d_ne_int : ∀ (a b c : ℤ) (r : ℝ), 0 < r → r < 1 →
      (b = a + 1 ∨ a = b + 1) →
      (1 - r) * (a : ℝ) + r * (b : ℝ) ≠ (c : ℝ) := by
    intro a b c r hr0 hr1 hab heq
    rcases hab with rfl | rfl
    · push_cast at heq
      exact no_int_in_Ioo (c - a) r hr0 hr1 (by push_cast; linarith)
    · push_cast at heq
      exact no_int_in_Ioo (c - b) (1 - r) (by linarith) (by linarith) (by push_cast; linarith)
  have seg1d_eq : ∀ (a b a' b' : ℤ) (r r' : ℝ),
      0 < r → r < 1 → 0 < r' → r' < 1 →
      (b = a + 1 ∨ a = b + 1) → (b' = a' + 1 ∨ a' = b' + 1) →
      (1 - r) * (a : ℝ) + r * (b : ℝ) = (1 - r') * (a' : ℝ) + r' * (b' : ℝ) →
      (a = a' ∧ b = b' ∧ r = r') ∨ (a = b' ∧ b = a') := by
    intro a b a' b' r r' hr0 hr1 hr'0 hr'1 hab hab' heq
    rcases hab with rfl | rfl <;> rcases hab' with rfl | rfl <;> push_cast at heq
    · have h0 : a - a' = 0 := int_eq_zero_of_Ioo (a - a') (by push_cast; linarith) (by push_cast; linarith)
      have ha : a = a' := by omega
      subst ha
      exact Or.inl ⟨rfl, rfl, by linarith⟩
    · have h0 : a - b' = 0 := int_eq_zero_of_Ioo (a - b') (by push_cast; linarith) (by push_cast; linarith)
      have ha : a = b' := by omega
      subst ha
      exact Or.inr ⟨rfl, rfl⟩
    · have h0 : a' - b = 0 := int_eq_zero_of_Ioo (a' - b) (by push_cast; linarith) (by push_cast; linarith)
      have ha : a' = b := by omega
      subst ha
      exact Or.inr ⟨rfl, rfl⟩
    · have h0 : b - b' = 0 := int_eq_zero_of_Ioo (b - b') (by push_cast; linarith) (by push_cast; linarith)
      have hb : b = b' := by omega
      subst hb
      exact Or.inl ⟨rfl, rfl, by linarith⟩
  have hnext_not_invol : ∀ k : Fin n, nextIdx (nextIdx k) ≠ k := by
    intro k hk
    have hval : ((k.1 + 1) % n + 1) % n = k.1 := congrArg Fin.val hk
    have hk2 := k.2
    by_cases h1 : k.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h2 : k.1 + 2 < n
      · rw [Nat.mod_eq_of_lt h2] at hval; omega
      · have hkn : k.1 + 2 = n := by omega
        rw [hkn, Nat.mod_self] at hval; omega
    · have hkn : k.1 + 1 = n := by omega
      rw [hkn, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hf_injOn : Set.InjOn f (Set.Ico 0 T) := by
    intro x hx x' hx' hfx
    have hm : Nat.floor x < n :=
      Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le hx.1) hx.2)
    have hm' : Nat.floor x' < n :=
      Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le hx'.1) hx'.2)
    let k : Fin n := ⟨Nat.floor x, hm⟩
    let k' : Fin n := ⟨Nat.floor x', hm'⟩
    let r : ℝ := x - (k.1 : ℝ)
    let r' : ℝ := x' - (k'.1 : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx.1)
    have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)
    have hr'0 : 0 ≤ r' := sub_nonneg.mpr (Nat.floor_le hx'.1)
    have hr'1 : r' < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x')
    rw [hf_seg k x (Nat.floor_le hx.1) (le_of_lt (Nat.lt_floor_add_one x)),
      hf_seg k' x' (Nat.floor_le hx'.1) (le_of_lt (Nat.lt_floor_add_one x'))] at hfx
    have hre : (1 - r) * ((L.get k).1 : ℝ) + r * ((L.get (nextIdx k)).1 : ℝ) =
        (1 - r') * ((L.get k').1 : ℝ) + r' * ((L.get (nextIdx k')).1 : ℝ) := by
      have := congrArg Complex.re hfx
      simpa [v, gridToC, r, r'] using this
    have him : (1 - r) * ((L.get k).2 : ℝ) + r * ((L.get (nextIdx k)).2 : ℝ) =
        (1 - r') * ((L.get k').2 : ℝ) + r' * ((L.get (nextIdx k')).2 : ℝ) := by
      have := congrArg Complex.im hfx
      simpa [v, gridToC, r, r'] using this
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos <;> rcases eq_or_lt_of_le hr'0 with hr'_eq | hr'_pos
    · have h1 : (L.get k).1 = (L.get k').1 := by
        have : ((L.get k).1 : ℝ) = ((L.get k').1 : ℝ) := by
          rw [← hr_eq, ← hr'_eq] at hre; linarith
        exact_mod_cast this
      have h2 : (L.get k).2 = (L.get k').2 := by
        have : ((L.get k).2 : ℝ) = ((L.get k').2 : ℝ) := by
          rw [← hr_eq, ← hr'_eq] at him; linarith
        exact_mod_cast this
      have hget : L.get k = L.get k' := Prod.ext h1 h2
      have hkk' : k = k' := (List.Nodup.get_inj_iff hNodup).mp hget
      have hval : (k.1 : ℝ) = (k'.1 : ℝ) := by rw [hkk']
      linarith
    · rcases hAdj k' with ⟨_, hyk'⟩ | ⟨_, hxk'⟩
      · exfalso
        rw [← hr_eq] at him
        exact seg1d_ne_int (L.get k').2 (L.get (nextIdx k')).2 (L.get k).2 r' hr'_pos hr'1
          (by tauto) (by linarith)
      · exfalso
        rw [← hr_eq] at hre
        exact seg1d_ne_int (L.get k').1 (L.get (nextIdx k')).1 (L.get k).1 r' hr'_pos hr'1
          (by tauto) (by linarith)
    · rcases hAdj k with ⟨_, hyk⟩ | ⟨_, hxk⟩
      · exfalso
        rw [← hr'_eq] at him
        exact seg1d_ne_int (L.get k).2 (L.get (nextIdx k)).2 (L.get k').2 r hr_pos hr1
          (by tauto) (by linarith)
      · exfalso
        rw [← hr'_eq] at hre
        exact seg1d_ne_int (L.get k).1 (L.get (nextIdx k)).1 (L.get k').1 r hr_pos hr1
          (by tauto) (by linarith)
    · rcases hAdj k with ⟨hxk, hyk⟩ | ⟨hyk, hxk⟩ <;> rcases hAdj k' with ⟨hxk', hyk'⟩ | ⟨hyk', hxk'⟩
      · have hx_eq : (L.get k).1 = (L.get k').1 := by
          have : ((L.get k).1 : ℝ) = ((L.get k').1 : ℝ) := by
            rw [← hxk, ← hxk'] at hre; linarith
          exact_mod_cast this
        rcases seg1d_eq (L.get k).2 (L.get (nextIdx k)).2 (L.get k').2 (L.get (nextIdx k')).2
            r r' hr_pos hr1 hr'_pos hr'1 (by tauto) (by tauto) him with ⟨hy_eq, _, hrr'⟩ | ⟨hy1, hy2⟩
        · have hget : L.get k = L.get k' := Prod.ext hx_eq hy_eq
          have hkk' : k = k' := (List.Nodup.get_inj_iff hNodup).mp hget
          have hval : (k.1 : ℝ) = (k'.1 : ℝ) := by rw [hkk']
          linarith
        · exfalso
          have hget1 : L.get k = L.get (nextIdx k') := Prod.ext (hx_eq.trans hxk') hy1
          have hget2 : L.get (nextIdx k) = L.get k' := Prod.ext (hxk.symm.trans hx_eq) hy2
          have hk1 : k = nextIdx k' := (List.Nodup.get_inj_iff hNodup).mp hget1
          have hk2 : nextIdx k = k' := (List.Nodup.get_inj_iff hNodup).mp hget2
          exact hnext_not_invol k' (hk1 ▸ hk2)
      · exfalso
        rw [← hxk] at hre
        exact seg1d_ne_int (L.get k').1 (L.get (nextIdx k')).1 (L.get k).1 r' hr'_pos hr'1
          (by tauto) (by linarith)
      · exfalso
        rw [← hxk'] at hre
        exact seg1d_ne_int (L.get k).1 (L.get (nextIdx k)).1 (L.get k').1 r hr_pos hr1
          (by tauto) (by linarith)
      · have hy_eq : (L.get k).2 = (L.get k').2 := by
          have : ((L.get k).2 : ℝ) = ((L.get k').2 : ℝ) := by
            rw [← hyk, ← hyk'] at him; linarith
          exact_mod_cast this
        rcases seg1d_eq (L.get k).1 (L.get (nextIdx k)).1 (L.get k').1 (L.get (nextIdx k')).1
            r r' hr_pos hr1 hr'_pos hr'1 (by tauto) (by tauto) hre with ⟨hx_eq, _, hrr'⟩ | ⟨hx1, hx2⟩
        · have hget : L.get k = L.get k' := Prod.ext hx_eq hy_eq
          have hkk' : k = k' := (List.Nodup.get_inj_iff hNodup).mp hget
          have hval : (k.1 : ℝ) = (k'.1 : ℝ) := by rw [hkk']
          linarith
        · exfalso
          have hget1 : L.get k = L.get (nextIdx k') := Prod.ext hx1 (hy_eq.trans hyk')
          have hget2 : L.get (nextIdx k) = L.get k' := Prod.ext hx2 (hyk.symm.trans hy_eq)
          have hk1 : k = nextIdx k' := (List.Nodup.get_inj_iff hNodup).mp hget1
          have hk2 : nextIdx k = k' := (List.Nodup.get_inj_iff hNodup).mp hget2
          exact hnext_not_invol k' (hk1 ▸ hk2)
  let F : AddCircle T → ℂ := AddCircle.liftIco T 0 f
  have hF_cont : Continuous F := AddCircle.liftIco_zero_continuous hf_end hf_cont.continuousOn
  have hF_inj : Function.Injective F := by
    intro a b hab
    have ha : (AddCircle.equivIco T 0 a : ℝ) ∈ Set.Ico 0 T := by
      simpa [zero_add] using (AddCircle.equivIco T 0 a).2
    have hb : (AddCircle.equivIco T 0 b : ℝ) ∈ Set.Ico 0 T := by
      simpa [zero_add] using (AddCircle.equivIco T 0 b).2
    have hval : f (AddCircle.equivIco T 0 a : ℝ) = f (AddCircle.equivIco T 0 b : ℝ) := hab
    have heq : (AddCircle.equivIco T 0 a : ℝ) = (AddCircle.equivIco T 0 b : ℝ) :=
      hf_injOn ha hb hval
    exact (AddCircle.equivIco T 0).injective (Subtype.ext heq)
  have hF_range : Set.range F = gridCycleTrace L := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      set x : ℝ := (AddCircle.equivIco T 0 a : ℝ)
      have hx : x ∈ Set.Ico 0 T := by simpa [zero_add] using (AddCircle.equivIco T 0 a).2
      have hm : Nat.floor x < n :=
        Nat.cast_lt.mp (lt_of_le_of_lt (Nat.floor_le hx.1) hx.2)
      let k : Fin n := ⟨Nat.floor x, hm⟩
      refine Set.mem_iUnion.mpr ⟨k, x - (k.1 : ℝ), sub_nonneg.mpr (Nat.floor_le hx.1),
        le_of_lt (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)), ?_⟩
      change f x = _
      exact hf_seg k x (Nat.floor_le hx.1) (le_of_lt (Nat.lt_floor_add_one x))
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨k, t, ht0, ht1, rfl⟩
      rcases eq_or_lt_of_le ht1 with rfl | htlt
      · refine ⟨((nextIdx k).1 : ℝ), ?_⟩
        have hmem : ((nextIdx k).1 : ℝ) ∈ Set.Ico 0 T :=
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (nextIdx k).2⟩
        change AddCircle.liftIco T 0 f ↑((nextIdx k).1 : ℝ) = _
        rw [AddCircle.liftIco_zero_coe_apply hmem]
        rw [hf_seg (nextIdx k) ((nextIdx k).1 : ℝ) le_rfl (by linarith)]
        simp [v]
      · refine ⟨((k.1 : ℝ) + t : ℝ), ?_⟩
        have hmem : (k.1 : ℝ) + t ∈ Set.Ico 0 T := by
          refine ⟨by positivity, ?_⟩
          have hk1 : (k.1 : ℝ) + 1 ≤ T := by
            change (k.1 : ℝ) + 1 ≤ (n : ℝ)
            exact_mod_cast k.2
          linarith
        change AddCircle.liftIco T 0 f ↑((k.1 : ℝ) + t : ℝ) = _
        rw [AddCircle.liftIco_zero_coe_apply hmem]
        rw [hf_seg k ((k.1 : ℝ) + t) (by linarith) (by linarith)]
        simp [v]
  refine ⟨F ∘ (AddCircle.homeomorphCircle hT_ne).symm,
    hF_cont.comp (AddCircle.homeomorphCircle hT_ne).symm.continuous,
    hF_inj.comp (AddCircle.homeomorphCircle hT_ne).symm.injective, ?_⟩
  rw [Set.range_comp, (AddCircle.homeomorphCircle hT_ne).symm.surjective.range_eq, Set.image_univ,
    hF_range]

/--
Helper 3 (Winding Number Separation for a Simple Grid Cycle):
For a simple grid cycle `L` avoiding `z₀ = ⟨1, 1/2⟩` that crosses `{ (t, 1/2) | t < 1 }` an
odd number of times, there exists an integer-valued function `w : ℂ → ℤ` that is continuous
(locally constant) on `(gridCycleTrace L)ᶜ`, nonzero at `z₀`, and identically `0` outside
some large ball.

Proof blueprint:
1. Define `W (z : ℂ) : ℝ := ∑ i : Fin L.length, Complex.arg ((v_{i+1} - z) / (v_i - z))`
   and `w (z : ℂ) : ℤ := Int.floor (W z / (2 * Real.pi) + 1 / 2)`.
2. For `z ∉ gridCycleTrace L`, each `(v_{i+1} - z) / (v_i - z)` lies in `Complex.slitPlane`
   (if it were `-t ≤ 0`, then `z = (1/(1+t)) v_{i+1} + (t/(1+t)) v_i ∈ gridSegC v_i v_{i+1}`),
   so `W` is continuous on `(gridCycleTrace L)ᶜ` by `Complex.continuousAt_arg`.
3. `Complex.exp (W z * I) = ∏ i, ((v_{i+1}-z)/(v_i-z)) / ‖(v_{i+1}-z)/(v_i-z)‖ = 1` by cyclic
   telescoping, so `W z = 2 * π * m` for some `m : ℤ` (`Complex.exp_eq_one_iff`). Hence
   `w z = m` and `w` is locally constant (hence `ContinuousOn w (gridCycleTrace L)ᶜ`).
4. Since `Complex.arg` is continuous at `1` with `arg 1 = 0`, for large `‖z‖` every term has
   `|(v_{i+1}-z)/(v_i-z) - 1| = 1 / ‖v_i - z‖ < δ`, giving `|W z| < π`, hence `w z = 0`.
5. At `z₀ = ⟨1, 1/2⟩`: let `θ_i = Complex.arg (v_i - z₀)` and
   `Δ_i = Complex.arg ((v_{i+1} - z₀)/(v_i - z₀)) - (θ_{i+1} - θ_i) ∈ 2πℤ`.
   Then `W z₀ = ∑ i, Δ_i` (since `∑ (θ_{i+1} - θ_i) = 0`).
   - If `crossesLeftRay v_i v_{i+1}`: `v_i - z₀` and `v_{i+1} - z₀` are conjugates with `Re < 0`,
     so `θ_{i+1} - θ_i ∈ ±(π, 2π)`, forcing `Δ_i = ∓ 2π`.
   - Otherwise: either both vertices have `Im` of the same sign, or both have `Re > 0`
     (since `z₀ ∉ gridSegC v_i v_{i+1}` rules out `x = 1`), so `|θ_{i+1} - θ_i| < π`,
     forcing `Δ_i = 0`.
   Thus `w z₀ = ∑_{crossesLeftRay} (±1) ≡ (card of crossesLeftRay) ≡ 1 (mod 2)`, so `w z₀ ≠ 0`.
-/
lemma gridCycle_winding_separates
    (L : List (ℤ × ℤ)) (hLen : 3 ≤ L.length) (hNodup : L.Nodup)
    (hAdj : ∀ i : Fin L.length, gridAdj (L.get i) (L.get (nextIdx i)))
    (hz₀ : (⟨1, (1 : ℝ) / 2⟩ : ℂ) ∉ gridCycleTrace L)
    (hOdd : Odd (Finset.univ.filter fun i : Fin L.length =>
      crossesLeftRay (L.get i) (L.get (nextIdx i))).card) :
    ∃ w : ℂ → ℤ,
      ContinuousOn w (gridCycleTrace L)ᶜ ∧
      w ⟨1, (1 : ℝ) / 2⟩ ≠ 0 ∧
      ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → w z = 0 := by
  have _ := hNodup
  have hLpos : 0 < L.length := by omega
  let nextEquiv : Fin L.length ≃ Fin L.length :=
    { toFun := nextIdx
      invFun := fun i => ⟨(i.1 + L.length - 1) % L.length, Nat.mod_lt _ hLpos⟩
      left_inv := fun i => by
        ext
        dsimp [nextIdx]
        by_cases h : i.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt h]
          have h1 : i.1 + 1 + L.length - 1 = i.1 + L.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have h1 : i.1 + 1 = L.length := by omega
          rw [h1, Nat.mod_self]
          have h2 : 0 + L.length - 1 = i.1 := by omega
          rw [h2, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        ext
        dsimp [nextIdx]
        by_cases h : i.1 = 0
        · rw [h]
          have h0 : 0 + L.length - 1 = L.length - 1 := by omega
          rw [h0, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]
          have h2 : L.length - 1 + 1 = L.length := by omega
          rw [h2, Nat.mod_self]
        · have h1 : i.1 + L.length - 1 = (i.1 - 1) + L.length := by omega
          have hlt : i.1 - 1 < L.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          have h2 : i.1 - 1 + 1 = i.1 := by omega
          rw [h2, Nat.mod_eq_of_lt i.2] }
  have hsum_next : ∀ f : Fin L.length → ℝ, ∑ i, f (nextIdx i) = ∑ i, f i :=
    fun f => Equiv.sum_comp nextEquiv f
  have hprod_next : ∀ f : Fin L.length → ℂ, ∏ i, f (nextIdx i) = ∏ i, f i :=
    fun f => Equiv.prod_comp nextEquiv f
  let v : Fin L.length → ℂ := fun i => gridToC (L.get i)
  let q : ℂ → Fin L.length → ℂ := fun z i => (v (nextIdx i) - z) / (v i - z)
  let W : ℂ → ℝ := fun z => ∑ i : Fin L.length, Complex.arg (q z i)
  let w : ℂ → ℤ := fun z => ⌊W z / (2 * Real.pi) + 1 / 2⌋
  have hv_mem : ∀ i : Fin L.length, v i ∈ gridCycleTrace L := fun i =>
    Set.mem_iUnion.mpr ⟨i, 0, le_rfl, zero_le_one, by simp [v]⟩
  have hz_ne : ∀ z ∉ gridCycleTrace L, ∀ i : Fin L.length, v i - z ≠ 0 := by
    intro z hz i hsub
    apply hz
    have : z = v i := (sub_eq_zero.mp hsub).symm
    rw [this]
    exact hv_mem i
  have hSlit : ∀ z ∉ gridCycleTrace L, ∀ i : Fin L.length, q z i ∈ Complex.slitPlane := by
    intro z hz i
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hre, him⟩
    set r : ℝ := -(q z i).re
    have hr0 : 0 ≤ r := by linarith
    have hq_eq : q z i = (-(r : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [r]
      · simp [him]
    have hne : v i - z ≠ 0 := hz_ne z hz i
    have hmul : v (nextIdx i) - z = (-(r : ℝ) : ℂ) * (v i - z) := by
      rw [← hq_eq]
      exact (div_mul_cancel₀ (v (nextIdx i) - z) hne).symm
    have h1r : 0 < 1 + r := by linarith
    have h1rC : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1r.ne'
    set t : ℝ := 1 / (1 + r)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one h1r]
      linarith
    have h1mt : 1 - t = r / (1 + r) := by
      dsimp [t]
      field_simp [h1r.ne']
      ring
    have hz_eq : z = ((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v (nextIdx i) := by
      apply mul_left_cancel₀ h1rC
      have hLHS : ((1 + r : ℝ) : ℂ) * z = (r : ℂ) * v i + v (nextIdx i) := by
        have : v (nextIdx i) - z = -(r : ℂ) * (v i - z) := by simpa using hmul
        push_cast
        linear_combination -this
      have hRHS : ((1 + r : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v (nextIdx i)) =
          (r : ℂ) * v i + v (nextIdx i) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hA : (1 + r) * (1 - t) = r := by
          rw [h1mt]
          field_simp [h1r.ne']
        have hB : (1 + r) * t = 1 := by
          dsimp [t]
          field_simp [h1r.ne']
        rw [hA, hB, Complex.ofReal_one, one_mul]
      exact hLHS.trans hRHS.symm
    exact hz (Set.mem_iUnion.mpr ⟨i, t, ht0, ht1, hz_eq⟩)
  have hexp_arg : ∀ u : ℂ, u ≠ 0 →
      Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u / (‖u‖ : ℂ) := by
    intro u hu
    have hnorm : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have h := Complex.norm_mul_exp_arg_mul_I u
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm]; exact h)
  have hW_int : ∀ z ∉ gridCycleTrace L, ∃ m : ℤ, W z = (m : ℝ) * (2 * Real.pi) := by
    intro z hz
    have hexp1 : Complex.exp ((W z : ℂ) * Complex.I) = 1 := by
      have hsum : (W z : ℂ) * Complex.I =
          ∑ i : Fin L.length, (Complex.arg (q z i) : ℂ) * Complex.I := by
        dsimp [W]
        push_cast
        rw [Finset.sum_mul]
      rw [hsum, Complex.exp_sum]
      let u : Fin L.length → ℂ := fun i => (v i - z) / (‖v i - z‖ : ℂ)
      have hu_ne : ∀ i : Fin L.length, u i ≠ 0 := fun i =>
        div_ne_zero (hz_ne z hz i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne z hz i)))
      have hterm : ∀ i : Fin L.length,
          Complex.exp ((Complex.arg (q z i) : ℂ) * Complex.I) = u (nextIdx i) / u i := by
        intro i
        have hq_ne : q z i ≠ 0 := div_ne_zero (hz_ne z hz (nextIdx i)) (hz_ne z hz i)
        rw [hexp_arg (q z i) hq_ne]
        dsimp [q, u]
        rw [norm_div, Complex.ofReal_div]
        have h1 : v i - z ≠ 0 := hz_ne z hz i
        have h2 : (‖v (nextIdx i) - z‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne z hz (nextIdx i)))
        have h3 : (‖v i - z‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
        field_simp [h1, h2, h3]
      simp_rw [hterm]
      rw [Finset.prod_div_distrib, hprod_next u]
      exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hu_ne i)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simpa [mul_assoc] using him
  have hW_eq_w : ∀ z ∉ gridCycleTrace L, W z = (w z : ℝ) * (2 * Real.pi) := by
    intro z hz
    obtain ⟨m, hm⟩ := hW_int z hz
    have hw_eq : w z = m := by
      dsimp [w]
      rw [hm, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [hw_eq, hm]
  have hw_cont : ContinuousOn w (gridCycleTrace L)ᶜ := by
    intro z hz
    have hW_at : ContinuousAt W z := by
      change Filter.Tendsto (fun x => ∑ i : Fin L.length, Complex.arg (q x i)) (𝓝 z)
        (𝓝 (∑ i : Fin L.length, Complex.arg (q z i)))
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have hq_at : ContinuousAt (fun x => q x i) z :=
        (continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (hz_ne z hz i)
      exact ContinuousAt.comp (g := Complex.arg) (f := fun x => q x i)
        (Complex.continuousAt_arg (hSlit z hz i)) hq_at
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp hW_at.continuousWithinAt Real.pi Real.pi_pos
    have hev : w =ᶠ[𝓝[(gridCycleTrace L)ᶜ] z] fun _ => w z := by
      refine Filter.eventually_iff_exists_mem.mpr
        ⟨(gridCycleTrace L)ᶜ ∩ Metric.ball z δ,
          inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z hδpos), ?_⟩
      rintro z' ⟨hz', hball⟩
      have hdist : |W z' - W z| < Real.pi := by
        simpa [Real.dist_eq] using hδ hz' (Metric.mem_ball.mp hball)
      rw [hW_eq_w z' hz', hW_eq_w z hz, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdist
      have hsub_lt : |(w z' : ℝ) - (w z : ℝ)| < 1 / 2 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        nlinarith
      rw [abs_lt] at hsub_lt
      have hlt1 : ((w z' - w z : ℤ) : ℝ) < (1 : ℤ) := by
        push_cast
        linarith
      have hgt1 : ((-1 : ℤ) : ℝ) < ((w z' - w z : ℤ) : ℝ) := by
        push_cast
        linarith
      have hlt1' : w z' - w z < 1 := Int.cast_lt.mp hlt1
      have hgt1' : -1 < w z' - w z := Int.cast_lt.mp hgt1
      dsimp only
      omega
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have hw_far : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → w z = 0 := by
    have hLposR : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr hLpos
    have hε : 0 < Real.pi / (L.length : ℝ) := div_pos Real.pi_pos hLposR
    have h1slit : (1 : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousAt_iff.mp (Complex.continuousAt_arg h1slit) (Real.pi / L.length) hε
    set M : ℝ := ∑ i : Fin L.length, ‖v i‖
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨M + (2 * M + 1) / δ, fun z hz => ?_⟩
    have hterm : ∀ i : Fin L.length, |Complex.arg (q z i)| < Real.pi / (L.length : ℝ) := by
      intro i
      have hvi : ‖v i‖ ≤ M := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have hvni : ‖v (nextIdx i)‖ ≤ M :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ (nextIdx i))
      have hnum : ‖v (nextIdx i) - v i‖ ≤ 2 * M := by
        calc ‖v (nextIdx i) - v i‖ ≤ ‖v (nextIdx i)‖ + ‖v i‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add hvni hvi
          _ = 2 * M := by ring
      have hden : (2 * M + 1) / δ < ‖v i - z‖ := by
        have htri : ‖z‖ - ‖v i‖ ≤ ‖v i - z‖ := by
          rw [norm_sub_rev]
          exact norm_sub_norm_le z (v i)
        linarith
      have hden_pos : 0 < ‖v i - z‖ := lt_trans (by positivity) hden
      have hden_ne : v i - z ≠ 0 := norm_ne_zero_iff.mp hden_pos.ne'
      have hq_sub : q z i - 1 = (v (nextIdx i) - v i) / (v i - z) := by
        dsimp [q]
        field_simp [hden_ne]
        ring
      have hdist_q : dist (q z i) 1 < δ := by
        rw [dist_eq_norm, hq_sub, norm_div, div_lt_iff₀ hden_pos]
        have h1 : 2 * M + 1 < ‖v i - z‖ * δ := (div_lt_iff₀ hδpos).mp hden
        linarith
      have harg := hδ hdist_q
      simpa [Real.dist_eq, Complex.arg_one] using harg
    have hW_lt : |W z| < Real.pi := by
      calc |W z| ≤ ∑ i : Fin L.length, |Complex.arg (q z i)| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _i : Fin L.length, (Real.pi / (L.length : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty ?_ (fun i _ => hterm i)
            exact ⟨⟨0, hLpos⟩, Finset.mem_univ _⟩
        _ = Real.pi := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ Real.pi hLposR.ne'
    rw [abs_lt] at hW_lt
    dsimp [w]
    rw [Int.floor_eq_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiv1 : -(1 / 2 : ℝ) < W z / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hdiv2 : W z / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    constructor <;> norm_num <;> linarith
  have hw_z₀ : w ⟨1, (1 : ℝ) / 2⟩ ≠ 0 := by
    set z₀ : ℂ := ⟨1, (1 : ℝ) / 2⟩
    let a : Fin L.length → ℂ := fun i => v i - z₀
    let θ : Fin L.length → ℝ := fun i => Complex.arg (a i)
    let Δ : Fin L.length → ℝ := fun i => Complex.arg (q z₀ i) - (θ (nextIdx i) - θ i)
    have hΔ_int : ∀ i : Fin L.length, ∃ k : ℤ, Δ i = (k : ℝ) * (2 * Real.pi) := by
      intro i
      have ha1 : a i ≠ 0 := hz_ne z₀ hz₀ i
      have ha2 : a (nextIdx i) ≠ 0 := hz_ne z₀ hz₀ (nextIdx i)
      have hq_ne : q z₀ i ≠ 0 := div_ne_zero ha2 ha1
      have hexp : Complex.exp ((Δ i : ℂ) * Complex.I) = 1 := by
        have hsplit : (Δ i : ℂ) * Complex.I =
            (Complex.arg (q z₀ i) : ℂ) * Complex.I -
              ((θ (nextIdx i) : ℂ) * Complex.I - (θ i : ℂ) * Complex.I) := by
          dsimp [Δ]
          push_cast
          ring
        rw [hsplit, Complex.exp_sub, Complex.exp_sub]
        rw [hexp_arg (q z₀ i) hq_ne, hexp_arg (a (nextIdx i)) ha2, hexp_arg (a i) ha1]
        have hq_eq : q z₀ i = a (nextIdx i) / a i := rfl
        rw [hq_eq, norm_div, Complex.ofReal_div]
        have hn1 : (‖a i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha1)
        have hn2 : (‖a (nextIdx i)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha2)
        field_simp [ha1, ha2, hn1, hn2]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      refine ⟨k, ?_⟩
      have him := congrArg Complex.im hk
      simpa [mul_assoc] using him
    choose k hk using hΔ_int
    have hW_sum : W z₀ = ((∑ i : Fin L.length, k i : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 : W z₀ = ∑ i : Fin L.length, (Δ i + (θ (nextIdx i) - θ i)) := by
        dsimp [W, Δ]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have htel : ∑ i : Fin L.length, (θ (nextIdx i) - θ i) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_next θ, sub_self]
      rw [h1, Finset.sum_add_distrib, htel, add_zero]
      simp_rw [hk]
      rw [← Finset.sum_mul]
      push_cast
      rfl
    have hw_sum : w z₀ = ∑ i : Fin L.length, k i := by
      have h2 := hW_eq_w z₀ hz₀
      rw [hW_sum] at h2
      have h3 : ((∑ i : Fin L.length, k i : ℤ) : ℝ) = (w z₀ : ℝ) :=
        mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h2
      exact (Int.cast_inj.mp h3).symm
    have hk_parity : ∀ i : Fin L.length,
        (2 : ℤ) ∣ (k i - if crossesLeftRay (L.get i) (L.get (nextIdx i)) then 1 else 0) := by
      intro i
      set p := L.get i
      set p' := L.get (nextIdx i)
      have ha_re : (a i).re = (p.1 : ℝ) - 1 := by simp [a, v, gridToC, z₀, p]
      have ha_im : (a i).im = (p.2 : ℝ) - 1 / 2 := by simp [a, v, gridToC, z₀, p]
      have ha'_re : (a (nextIdx i)).re = (p'.1 : ℝ) - 1 := by simp [a, v, gridToC, z₀, p']
      have ha'_im : (a (nextIdx i)).im = (p'.2 : ℝ) - 1 / 2 := by simp [a, v, gridToC, z₀, p']
      have hq_lo : -Real.pi < Complex.arg (q z₀ i) := Complex.neg_pi_lt_arg _
      have hq_hi : Complex.arg (q z₀ i) < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (hSlit z₀ hz₀ i))
      have hθ_lo : -Real.pi < θ i := Complex.neg_pi_lt_arg _
      have hθ'_lo : -Real.pi < θ (nextIdx i) := Complex.neg_pi_lt_arg _
      have hθ_im_ne : (a i).im ≠ 0 := by
        rw [ha_im]
        intro h0
        have h2 : ((2 * p.2 : ℤ) : ℝ) = (1 : ℤ) := by
          push_cast
          linarith
        have h2' : 2 * p.2 = 1 := Int.cast_inj.mp h2
        omega
      have hθ'_im_ne : (a (nextIdx i)).im ≠ 0 := by
        rw [ha'_im]
        intro h0
        have h2 : ((2 * p'.2 : ℤ) : ℝ) = (1 : ℤ) := by
          push_cast
          linarith
        have h2' : 2 * p'.2 = 1 := Int.cast_inj.mp h2
        omega
      have hθ_hi : θ i < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hθ_im_ne)
      have hθ'_hi : θ (nextIdx i) < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hθ'_im_ne)
      have hzero : |θ (nextIdx i) - θ i| < Real.pi → k i = 0 := by
        intro hdiff
        rw [abs_lt] at hdiff
        have hΔ_lo : -(2 * Real.pi) < (k i : ℝ) * (2 * Real.pi) := by
          rw [← hk i]
          dsimp [Δ]
          linarith
        have hΔ_hi : (k i : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
          rw [← hk i]
          dsimp [Δ]
          linarith
        have hpi : 0 < Real.pi := Real.pi_pos
        have hk_lo : ((-1 : ℤ) : ℝ) < (k i : ℝ) := by push_cast; nlinarith
        have hk_hi : (k i : ℝ) < (1 : ℤ) := by push_cast; nlinarith
        have hk_lo' : -1 < k i := Int.cast_lt.mp hk_lo
        have hk_hi' : k i < 1 := Int.cast_lt.mp hk_hi
        omega
      have hmid_contra : p.1 = 1 → p'.1 = 1 → ((p.2 = 0 ∧ p'.2 = 1) ∨ (p.2 = 1 ∧ p'.2 = 0)) →
          False := by
        intro hp1 hp'1 hy
        apply hz₀
        refine Set.mem_iUnion.mpr ⟨i, 1 / 2, by norm_num, by norm_num, ?_⟩
        change z₀ = ((1 - 1 / 2 : ℝ) : ℂ) * gridToC p + ((1 / 2 : ℝ) : ℂ) * gridToC p'
        apply Complex.ext
        · simp [gridToC, z₀, hp1, hp'1]
        · rcases hy with ⟨hp2, hp'2⟩ | ⟨hp2, hp'2⟩
          · simp [gridToC, z₀, hp2, hp'2]
          · simp [gridToC, z₀, hp2, hp'2]
            norm_num
      by_cases hp2 : 1 ≤ p.2 <;> by_cases hp'2 : 1 ≤ p'.2
      · have hnot : ¬ crossesLeftRay p p' := by
          unfold crossesLeftRay
          omega
        rw [if_neg hnot, sub_zero]
        have h1 : 0 ≤ θ i := by
          refine Complex.arg_nonneg_iff.mpr ?_
          rw [ha_im]
          have : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
          linarith
        have h2 : 0 ≤ θ (nextIdx i) := by
          refine Complex.arg_nonneg_iff.mpr ?_
          rw [ha'_im]
          have : (1 : ℝ) ≤ (p'.2 : ℝ) := by exact_mod_cast hp'2
          linarith
        have hk0 : k i = 0 := hzero (abs_lt.mpr ⟨by linarith, by linarith⟩)
        rw [hk0]
        exact dvd_zero 2
      · have hadj : gridAdj p p' := hAdj i
        have hstep : p.1 = p'.1 ∧ p.2 = 1 ∧ p'.2 = 0 := by
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, _⟩ <;> omega
        rcases lt_trichotomy p.1 1 with hlt | heq | hgt
        · have hcross : crossesLeftRay p p' := ⟨hstep.1, hlt, Or.inr ⟨hstep.2.1, hstep.2.2⟩⟩
          rw [if_pos hcross]
          have hθ_gt : Real.pi / 2 < θ i := by
            by_contra hle
            push Not at hle
            rcases Complex.arg_le_pi_div_two_iff.mp hle with hre | him
            · rw [ha_re] at hre
              have : (p.1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p.1 ≤ 0)
              linarith
            · rw [ha_im, hstep.2.1] at him
              norm_num at him
          have hθ'_lt : θ (nextIdx i) < -(Real.pi / 2) := by
            by_contra hge
            push Not at hge
            rcases Complex.neg_pi_div_two_le_arg_iff.mp hge with hre | him
            · rw [ha'_re, ← hstep.1] at hre
              have : (p.1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p.1 ≤ 0)
              linarith
            · rw [ha'_im, hstep.2.2] at him
              norm_num at him
          have hΔ_lo : 0 < (k i : ℝ) * (2 * Real.pi) := by
            rw [← hk i]; dsimp [Δ]; linarith
          have hΔ_hi : (k i : ℝ) * (2 * Real.pi) < 3 * Real.pi := by
            rw [← hk i]; dsimp [Δ]; linarith
          have hpi : 0 < Real.pi := Real.pi_pos
          have hk_loR : ((0 : ℤ) : ℝ) < (k i : ℝ) := by push_cast; nlinarith
          have hk_hiR : (k i : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; nlinarith
          have hk_lo : (0 : ℤ) < k i := Int.cast_lt.mp hk_loR
          have hk_hi : k i < (2 : ℤ) := Int.cast_lt.mp hk_hiR
          have hk1 : k i = 1 := by omega
          rw [hk1, sub_self]
          exact dvd_zero 2
        · exact False.elim (hmid_contra heq (hstep.1.symm.trans heq) (Or.inr ⟨hstep.2.1, hstep.2.2⟩))
        · have hnot : ¬ crossesLeftRay p p' := by
            unfold crossesLeftRay
            omega
          rw [if_neg hnot, sub_zero]
          have h1 : |θ i| < Real.pi / 2 := by
            refine Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
            rw [ha_re]
            have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.1)
            linarith
          have h2 : |θ (nextIdx i)| < Real.pi / 2 := by
            refine Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
            rw [ha'_re, ← hstep.1]
            have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.1)
            linarith
          rw [abs_lt] at h1 h2
          have hk0 : k i = 0 := hzero (abs_lt.mpr ⟨by linarith, by linarith⟩)
          rw [hk0]
          exact dvd_zero 2
      · have hadj : gridAdj p p' := hAdj i
        have hstep : p.1 = p'.1 ∧ p.2 = 0 ∧ p'.2 = 1 := by
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, _⟩ <;> omega
        rcases lt_trichotomy p.1 1 with hlt | heq | hgt
        · have hcross : crossesLeftRay p p' := ⟨hstep.1, hlt, Or.inl ⟨hstep.2.1, hstep.2.2⟩⟩
          rw [if_pos hcross]
          have hθ_lt : θ i < -(Real.pi / 2) := by
            by_contra hge
            push Not at hge
            rcases Complex.neg_pi_div_two_le_arg_iff.mp hge with hre | him
            · rw [ha_re] at hre
              have : (p.1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p.1 ≤ 0)
              linarith
            · rw [ha_im, hstep.2.1] at him
              norm_num at him
          have hθ'_gt : Real.pi / 2 < θ (nextIdx i) := by
            by_contra hle
            push Not at hle
            rcases Complex.arg_le_pi_div_two_iff.mp hle with hre | him
            · rw [ha'_re, ← hstep.1] at hre
              have : (p.1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p.1 ≤ 0)
              linarith
            · rw [ha'_im, hstep.2.2] at him
              norm_num at him
          have hΔ_lo : -(3 * Real.pi) < (k i : ℝ) * (2 * Real.pi) := by
            rw [← hk i]; dsimp [Δ]; linarith
          have hΔ_hi : (k i : ℝ) * (2 * Real.pi) < 0 := by
            rw [← hk i]; dsimp [Δ]; linarith
          have hpi : 0 < Real.pi := Real.pi_pos
          have hk_loR : ((-2 : ℤ) : ℝ) < (k i : ℝ) := by push_cast; nlinarith
          have hk_hiR : (k i : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith
          have hk_lo : (-2 : ℤ) < k i := Int.cast_lt.mp hk_loR
          have hk_hi : k i < (0 : ℤ) := Int.cast_lt.mp hk_hiR
          have hk1 : k i = -1 := by omega
          rw [hk1]
          exact ⟨-1, by norm_num⟩
        · exact False.elim (hmid_contra heq (hstep.1.symm.trans heq) (Or.inl ⟨hstep.2.1, hstep.2.2⟩))
        · have hnot : ¬ crossesLeftRay p p' := by
            unfold crossesLeftRay
            omega
          rw [if_neg hnot, sub_zero]
          have h1 : |θ i| < Real.pi / 2 := by
            refine Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
            rw [ha_re]
            have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.1)
            linarith
          have h2 : |θ (nextIdx i)| < Real.pi / 2 := by
            refine Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ?_)
            rw [ha'_re, ← hstep.1]
            have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.1)
            linarith
          rw [abs_lt] at h1 h2
          have hk0 : k i = 0 := hzero (abs_lt.mpr ⟨by linarith, by linarith⟩)
          rw [hk0]
          exact dvd_zero 2
      · have hnot : ¬ crossesLeftRay p p' := by
          unfold crossesLeftRay
          omega
        rw [if_neg hnot, sub_zero]
        have h1 : θ i < 0 := by
          refine Complex.arg_neg_iff.mpr ?_
          rw [ha_im]
          have : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p.2 ≤ 0)
          linarith
        have h2 : θ (nextIdx i) < 0 := by
          refine Complex.arg_neg_iff.mpr ?_
          rw [ha'_im]
          have : (p'.2 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p'.2 ≤ 0)
          linarith
        have hk0 : k i = 0 := hzero (abs_lt.mpr ⟨by linarith, by linarith⟩)
        rw [hk0]
        exact dvd_zero 2
    have hdvd : (2 : ℤ) ∣
        ∑ i : Fin L.length,
          (k i - if crossesLeftRay (L.get i) (L.get (nextIdx i)) then 1 else 0) :=
      Finset.dvd_sum fun i _ => hk_parity i
    rw [Finset.sum_sub_distrib, ← hw_sum] at hdvd
    have hcard_eq :
        (∑ i : Fin L.length,
          if crossesLeftRay (L.get i) (L.get (nextIdx i)) then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun i : Fin L.length =>
          crossesLeftRay (L.get i) (L.get (nextIdx i))).card : ℤ) := by
      simp [Finset.sum_boole]
    rw [hcard_eq] at hdvd
    intro hw0
    rw [hw0, zero_sub, dvd_neg] at hdvd
    obtain ⟨r, hr⟩ := hdvd
    obtain ⟨m, hm⟩ := hOdd
    omega
  exact ⟨w, hw_cont, hw_z₀, hw_far⟩

end PlanarSeparation

section SphereGlue

/-- Homeomorphism between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
private noncomputable def e2HomeoC : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  continuous_toFun :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (0 : Fin 2))).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (1 : Fin 2))).mul
        continuous_const)
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
      continuous_pi fun i => by
        fin_cases i
        · simpa using Complex.continuous_re
        · simpa using Complex.continuous_im

private lemma fact_finrank_e3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

/-- Positive separation distance between a compact set and a disjoint closed set in `ℂ`. -/
private lemma exists_pos_dist_compact_closed {F₁ F₂ : Set ℂ}
    (hF₁ : IsCompact F₁) (hF₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ F₁, ∀ q ∈ F₂, δ ≤ ‖p - q‖ := by
  by_cases hne : F₁.Nonempty
  · have hrad : ∀ p : F₁, ∃ r : ℝ, 0 < r ∧ Metric.ball (p : ℂ) (2 * r) ⊆ F₂ᶜ := by
      intro ⟨p, hp⟩
      have hp' : p ∈ F₂ᶜ := fun h => hdisj.le_bot ⟨hp, h⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF₂.isOpen_compl p hp'
      refine ⟨ε / 2, half_pos hε, ?_⟩
      simpa [mul_div_cancel₀ ε (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
    choose r hrpos hrball using hrad
    obtain ⟨t, ht⟩ := hF₁.elim_finite_subcover (fun p : F₁ => Metric.ball (p : ℂ) (r p))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrpos ⟨p, hp⟩)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hne
      have hmem := ht hp₀
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨p₁, hp₁t, _⟩ := hmem
      exact ⟨p₁, hp₁t⟩
    refine ⟨t.inf' ht_ne r, (Finset.lt_inf'_iff ht_ne).mpr (fun p _ => hrpos p), ?_⟩
    intro p hp q hq
    have hmem := ht hp
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p₀, hp₀t, hp_ball⟩ := hmem
    by_contra hlt
    push Not at hlt
    have hle : t.inf' ht_ne r ≤ r p₀ := Finset.inf'_le r hp₀t
    have hdist_q : dist q (p₀ : ℂ) < 2 * r p₀ := by
      have h1 : dist q (p₀ : ℂ) ≤ dist q p + dist p (p₀ : ℂ) := dist_triangle q p p₀
      have h2 : dist q p = ‖p - q‖ := by rw [dist_comm, dist_eq_norm]
      have h3 : dist p (p₀ : ℂ) < r p₀ := Metric.mem_ball.mp hp_ball
      linarith
    exact hrball p₀ (Metric.mem_ball.mpr hdist_q) hq
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, one_pos, fun _ hp => False.elim hp⟩

end SphereGlue

theorem OMA.solution : type_of% @OMA.S_mo_430056.main := by
  intro n D _hD x y hx hy
  set U : Set S2 := ⋃ i, interior (D i)
  have hUopen : IsOpen U := isOpen_iUnion fun i => isOpen_interior
  constructor
  · -- (⇒) Easy direction: if x and y are in the same connected component of Uᶜ,
    -- no Jordan curve C ⊆ U can separate them.
    intro hcomp ⟨C, _hJC, hCU, hxC, _hyC, hSep⟩
    have hUcCc : Uᶜ ⊆ Cᶜ := Set.compl_subset_compl.mpr hCU
    have hsub : connectedComponentIn Uᶜ x ⊆ connectedComponentIn Cᶜ x :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) ((connectedComponentIn_subset Uᶜ x).trans hUcCc)
    have hyIn : y ∈ connectedComponentIn Cᶜ x := by
      apply hsub
      rw [hcomp]
      exact mem_connectedComponentIn hy
    exact hSep (connectedComponentIn_eq hyIn)
  · -- (⇐) Contrapositive: if x and y are in different components of Uᶜ,
    -- construct a Jordan curve C ⊆ U separating x and y.
    intro hnoC
    by_contra hneq
    -- Step 1: Šura-Bura on compact Hausdorff space Uᶜ.
    have hUcClosed : IsClosed Uᶜ := hUopen.isClosed_compl
    have hUcCompact : IsCompact Uᶜ := hUcClosed.isCompact
    have : CompactSpace ↑(Uᶜ) := isCompact_iff_compactSpace.mp hUcCompact
    have hxy_comp : (⟨y, hy⟩ : ↑(Uᶜ)) ∉ connectedComponent (⟨x, hx⟩ : ↑(Uᶜ)) := by
      intro hmem
      apply hneq
      have : y ∈ connectedComponentIn Uᶜ x := by
        rw [connectedComponentIn_eq_image hx]
        exact ⟨⟨y, hy⟩, hmem, rfl⟩
      exact connectedComponentIn_eq this
    rw [connectedComponent_eq_iInter_isClopen] at hxy_comp
    simp only [mem_iInter, not_forall] at hxy_comp
    obtain ⟨⟨S, hSclopen, hxS⟩, hyS⟩ := hxy_comp
    set K₁ : Set S2 := Subtype.val '' S
    set K₂ : Set S2 := Subtype.val '' Sᶜ
    have hK₁_closed : IsClosed K₁ :=
      hUcClosed.isClosedMap_subtype_val S hSclopen.isClosed
    have hK₂_closed : IsClosed K₂ :=
      hUcClosed.isClosedMap_subtype_val Sᶜ hSclopen.compl.isClosed
    have hK₁_compact : IsCompact K₁ := hK₁_closed.isCompact
    have hxK₁ : x ∈ K₁ := ⟨⟨x, hx⟩, hxS, rfl⟩
    have hyK₂ : y ∈ K₂ := ⟨⟨y, hy⟩, hyS, rfl⟩
    have hK_disj : Disjoint K₁ K₂ := by
      rw [Set.disjoint_left]
      rintro p ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have : a = b := Subtype.ext hba.symm
      exact hb (this ▸ ha)
    have hK_union : K₁ ∪ K₂ = Uᶜ := by
      ext p
      constructor
      · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2
      · intro hp
        by_cases h : (⟨p, hp⟩ : ↑(Uᶜ)) ∈ S
        · exact Or.inl ⟨⟨p, hp⟩, h, rfl⟩
        · exact Or.inr ⟨⟨p, hp⟩, h, rfl⟩
    have hxy_ne : x ≠ y := by
      rintro rfl
      exact hK_disj.le_bot ⟨hxK₁, hyK₂⟩
    -- Step 2: Stereographic projection S2 \ {y} ≃ₜ ℂ via stereographic' 2 y.
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := fact_finrank_e3
    let st := stereographic' 2 (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let φ : S2 → ℂ := fun p => e2HomeoC (st p)
    let φInv : ℂ → S2 := fun z => st.symm (e2HomeoC.symm z)
    have hφ_cont : ContinuousOn φ {y}ᶜ := by
      refine e2HomeoC.continuous.comp_continuousOn ?_
      simpa [st, stereographic'_source] using st.continuousOn
    have hφInv_cont : Continuous φInv := by
      have hst_symm : Continuous st.symm :=
        continuousOn_univ.mp (by simpa [st, stereographic'_target] using st.symm.continuousOn)
      exact hst_symm.comp e2HomeoC.symm.continuous
    have hφInv_mem : ∀ z : ℂ, φInv z ≠ y := by
      intro z hz
      have hmem : st.symm (e2HomeoC.symm z) ∈ st.source :=
        st.map_target (by simp [st, stereographic'_target])
      rw [stereographic'_source] at hmem
      exact hmem hz
    have hφ_left : ∀ p : S2, p ≠ y → φInv (φ p) = p := by
      intro p hp
      simp only [φ, φInv, Homeomorph.symm_apply_apply]
      exact st.left_inv (by simpa [st, stereographic'_source] using hp)
    have hφ_right : ∀ z : ℂ, φ (φInv z) = z := by
      intro z
      simp only [φ, φInv]
      rw [st.right_inv (by simp [st, stereographic'_target]), Homeomorph.apply_symm_apply]
    have hφInv_inj : Function.Injective φInv := Function.LeftInverse.injective hφ_right
    -- Image sets F₁' = φ '' K₁ (compact) and F₂' = φInv ⁻¹' K₂ (closed), disjoint!
    have hK₁_sub : K₁ ⊆ {y}ᶜ := by
      intro p hp hpy
      subst hpy
      exact hK_disj.le_bot ⟨hp, hyK₂⟩
    set F₁' : Set ℂ := φ '' K₁
    set F₂' : Set ℂ := φInv ⁻¹' K₂
    have hF₁'_compact : IsCompact F₁' := hK₁_compact.image_of_continuousOn (hφ_cont.mono hK₁_sub)
    have hF₂'_closed : IsClosed F₂' := hK₂_closed.preimage hφInv_cont
    have hF'_disj : Disjoint F₁' F₂' := by
      rw [Set.disjoint_left]
      rintro z ⟨p, hpK₁, rfl⟩ hmem₂
      have hpy : p ≠ y := hK₁_sub hpK₁
      have hpK₂ : p ∈ K₂ := by
        simpa [F₂', hφ_left p hpy] using hmem₂
      exact hK_disj.le_bot ⟨hpK₁, hpK₂⟩
    -- Step 3: Affine scaling ψ : ℂ ≃ₜ ℂ sending φ x ↦ ⟨1, 1/2⟩ with dist(F₁, F₂) ≥ 10.
    obtain ⟨δ, hδpos, hδdist⟩ := exists_pos_dist_compact_closed hF₁'_compact hF₂'_closed hF'_disj
    set c : ℝ := 10 / δ
    have hcpos : 0 < c := div_pos (by norm_num) hδpos
    set z₀ : ℂ := ⟨1, (1 : ℝ) / 2⟩
    let ψ : ℂ ≃ₜ ℂ :=
      { toFun := fun z => (c : ℂ) * (z - φ x) + z₀
        invFun := fun z => ((c⁻¹ : ℝ) : ℂ) * (z - z₀) + φ x
        left_inv := fun z => by
          have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
          simp only [add_sub_cancel_right]
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hcpos.ne',
            Complex.ofReal_one, one_mul, sub_add_cancel]
        right_inv := fun z => by
          simp only [add_sub_cancel_right]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne',
            Complex.ofReal_one, one_mul, sub_add_cancel]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    set F₁ : Set ℂ := ψ '' F₁'
    set F₂ : Set ℂ := ψ '' F₂'
    have hF₁_compact : IsCompact F₁ := hF₁'_compact.image ψ.continuous
    have hF₂_closed : IsClosed F₂ := ψ.isClosedMap F₂' hF₂'_closed
    have hz₀_mem : z₀ ∈ F₁ := by
      refine ⟨φ x, ⟨x, hxK₁, rfl⟩, ?_⟩
      simp [ψ]
    have hF_dist : ∀ p ∈ F₁, ∀ q ∈ F₂, (10 : ℝ) ≤ ‖p - q‖ := by
      rintro _ ⟨p', hp', rfl⟩ _ ⟨q', hq', rfl⟩
      have hsub : ψ p' - ψ q' = (c : ℂ) * (p' - q') := by
        simp [ψ]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
      have hle := hδdist p' hp' q' hq'
      have : 10 = c * δ := by
        simp only [c]
        field_simp [hδpos.ne']
      rw [this]
      exact mul_le_mul_of_nonneg_left hle hcpos.le
    -- Step 4: Invoke the three planar helper lemmas!
    obtain ⟨L, hLen, hNodup, hAdj, hDisjTrace, hOdd⟩ :=
      brick_wall_cycle_exists hF₁_compact hF₂_closed hz₀_mem hF_dist
    obtain ⟨γC, hγC_cont, hγC_inj, hγC_range⟩ :=
      gridCycle_isJordanCurve L hLen hNodup hAdj
    have hz₀_not_trace : z₀ ∉ gridCycleTrace L := fun hmem =>
      hDisjTrace.le_bot ⟨hmem, Or.inl hz₀_mem⟩
    obtain ⟨w, hw_cont, hw_z₀, R, hw_far⟩ :=
      gridCycle_winding_separates L hLen hNodup hAdj hz₀_not_trace hOdd
    -- Step 5: Pull the Jordan curve and separating locally-constant function back to S2!
    let γ : Circle → S2 := fun t => φInv (ψ.symm (γC t))
    set C : Set S2 := Set.range γ
    have hJC : IsJordanCurve C :=
      ⟨γ, hφInv_cont.comp (ψ.symm.continuous.comp hγC_cont),
        hφInv_inj.comp (ψ.symm.injective.comp hγC_inj), rfl⟩
    have hCU : C ⊆ U := by
      rintro _ ⟨t, rfl⟩
      have htrace : γC t ∈ gridCycleTrace L := hγC_range ▸ Set.mem_range_self t
      have hnotF₁ : γC t ∉ F₁ := fun h => hDisjTrace.le_bot ⟨htrace, Or.inl h⟩
      have hnotF₂ : γC t ∉ F₂ := fun h => hDisjTrace.le_bot ⟨htrace, Or.inr h⟩
      by_contra hnotU
      have hmemUc : φInv (ψ.symm (γC t)) ∈ Uᶜ := hnotU
      rw [← hK_union] at hmemUc
      rcases hmemUc with hK₁ | hK₂
      · apply hnotF₁
        refine ⟨ψ.symm (γC t), ?_, ψ.apply_symm_apply _⟩
        refine ⟨φInv (ψ.symm (γC t)), hK₁, ?_⟩
        exact hφ_right _
      · apply hnotF₂
        exact ⟨ψ.symm (γC t), hK₂, ψ.apply_symm_apply _⟩
    have hxC : x ∉ C := fun h => hx (hCU h)
    have hyC : y ∉ C := fun h => hy (hCU h)
    -- Define W : S2 → ℤ by W(y) = 0 and W(p) = w(ψ(φ(p))) for p ≠ y.
    let W : S2 → ℤ := fun p => if p = y then 0 else w (ψ (φ p))
    have hW_x : W x ≠ 0 := by
      simp only [W, if_neg hxy_ne]
      have : ψ (φ x) = z₀ := by simp [ψ]
      rw [this]
      exact hw_z₀
    have hW_y : W y = 0 := if_pos rfl
    have hW_cont : ContinuousOn W Cᶜ := by
      intro p hp
      by_cases hpy : p = y
      · rw [hpy]
        -- Neighborhood of y: complement of compact image of closedBall 0 (max R 0).
        set R' : ℝ := max R 0
        set B : Set S2 := φInv '' (ψ.symm '' Metric.closedBall (0 : ℂ) R')
        have hB_compact : IsCompact B :=
          ((isCompact_closedBall (0 : ℂ) R').image ψ.symm.continuous).image hφInv_cont
        have hB_closed : IsClosed B := hB_compact.isClosed
        have hy_not_B : y ∉ B := by
          rintro ⟨z, _, hz⟩
          exact hφInv_mem z hz
        have hV_nhds : Bᶜ ∈ 𝓝 y := hB_closed.isOpen_compl.mem_nhds hy_not_B
        have hEq : ∀ q ∈ Bᶜ, W q = 0 := by
          intro q hq
          by_cases hqy : q = y
          · simp [W, hqy]
          · simp only [W, if_neg hqy]
            apply hw_far
            by_contra hle
            push Not at hle
            apply hq
            refine ⟨φ q, ⟨ψ (φ q), ?_, ψ.symm_apply_apply _⟩, hφ_left q hqy⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact le_trans hle (le_max_left R 0)
        refine ContinuousAt.continuousWithinAt ?_
        have hconst : W =ᶠ[𝓝 y] fun _ => (0 : ℤ) :=
          Filter.eventually_of_mem hV_nhds hEq
        exact continuousAt_const.congr hconst.symm
      · -- At p ≠ y, p ∈ Cᶜ, so ψ (φ p) ∉ gridCycleTrace L.
        have hnot_trace : ψ (φ p) ∉ gridCycleTrace L := by
          intro hmem
          rw [← hγC_range] at hmem
          obtain ⟨t, ht⟩ := hmem
          apply hp
          refine ⟨t, ?_⟩
          change φInv (ψ.symm (γC t)) = p
          rw [ht, ψ.symm_apply_apply, hφ_left p hpy]
        have hW_eq : W =ᶠ[𝓝 p] fun q => w (ψ (φ q)) := by
          refine Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hpy) ?_
          intro q hqy
          have hqy' : q ≠ y := hqy
          simp [W, hqy']
        have hφ_at : ContinuousAt φ p :=
          hφ_cont.continuousAt (isOpen_compl_singleton.mem_nhds hpy)
        have hψφ_at : ContinuousAt (fun q => ψ (φ q)) p :=
          ψ.continuous.continuousAt.comp hφ_at
        have hTrace_closed : IsClosed (gridCycleTrace L) := by
          rw [← hγC_range]
          exact (isCompact_range hγC_cont).isClosed
        have hw_at : ContinuousAt w (ψ (φ p)) :=
          hw_cont.continuousAt (hTrace_closed.isOpen_compl.mem_nhds hnot_trace)
        exact ((ContinuousAt.comp (g := w) (f := fun q => ψ (φ q)) hw_at hψφ_at).congr
          hW_eq.symm).continuousWithinAt
    -- Since W is continuous on Cᶜ into discrete ℤ, W is constant on connectedComponentIn Cᶜ x.
    have hSep : Separates C x y := by
      refine ⟨hxC, hyC, fun hcomp => ?_⟩
      have hconn : IsConnected (W '' connectedComponentIn Cᶜ x) :=
        (isConnected_connectedComponentIn_iff.mpr hxC).image W
          (hW_cont.mono (connectedComponentIn_subset Cᶜ x))
      have hsubsing : (W '' connectedComponentIn Cᶜ x).Subsingleton :=
        hconn.isPreconnected.subsingleton
      have hWx_mem : W x ∈ W '' connectedComponentIn Cᶜ x :=
        ⟨x, mem_connectedComponentIn hxC, rfl⟩
      have hWy_mem : W y ∈ W '' connectedComponentIn Cᶜ x := by
        refine ⟨y, ?_, rfl⟩
        rw [hcomp]
        exact mem_connectedComponentIn hyC
      have hEq : W x = W y := hsubsing hWx_mem hWy_mem
      exact hW_x (hEq.trans hW_y)
    exact hnoC ⟨C, hJC, hCU, hSep⟩
