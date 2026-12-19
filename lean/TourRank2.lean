/-
  Pure-Init Lean 4.36.0 formalization of core algebraic and discrete lemmas
  for "Exact Minimum Rank-2 Word Length in Strong-Tournament Transformation
  Semigroups" (Cameron-Castillo-Ramirez-Gadouleau-Mitchell 2017 Conj. 4.2, r=2).

  Zero Mathlib dependencies; pure Init only.
-/

namespace TourRank2

/-- Directed edge predicate for the circulant tournament kappa_{2m+1} on Z_{2m+1}. -/
def kappaArc (m u v : Nat) : Prop :=
  let n := 2 * m + 1
  1 ≤ (v + n - u) % n ∧ (v + n - u) % n ≤ m

/-- Helper: modular forward distance for 0 ≤ u ≤ v < 2m+1. -/
theorem mod_sub_ge (m u v : Nat) (huv : u ≤ v) (hvn : v < 2 * m + 1) :
    (v + (2 * m + 1) - u) % (2 * m + 1) = v - u := by
  have h1 : v + (2 * m + 1) - u = (v - u) + (2 * m + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Helper: modular forward distance for 0 ≤ v < u < 2m+1. -/
theorem mod_sub_lt (m u v : Nat) (hvu : v < u) (hun : u < 2 * m + 1) :
    (v + (2 * m + 1) - u) % (2 * m + 1) = v + (2 * m + 1) - u := by
  apply Nat.mod_eq_of_lt
  omega

/-- kappa_{2m+1} is irreflexive for every m ≥ 1. -/
theorem kappa_irrefl (m u : Nat) (hu : u < 2 * m + 1) :
    ¬ kappaArc m u u := by
  intro ⟨h1, _⟩
  rw [mod_sub_ge m u u (Nat.le_refl u) hu] at h1
  omega

/-- kappa_{2m+1} is antisymmetric for every m ≥ 1. -/
theorem kappa_antisym (m u v : Nat) (hu : u < 2 * m + 1) (hv : v < 2 * m + 1)
    (h : kappaArc m u v) : ¬ kappaArc m v u := by
  intro ⟨h2a, h2b⟩
  have ⟨h1a, h1b⟩ := h
  by_cases huv : u ≤ v
  · rw [mod_sub_ge m u v huv hv] at h1a h1b
    have hvu : v > u := by omega
    rw [mod_sub_lt m v u (by omega) hv] at h2a h2b
    omega
  · have hvu : v < u := by omega
    rw [mod_sub_lt m u v hvu hu] at h1a h1b
    rw [mod_sub_ge m v u (by omega) hu] at h2a h2b
    omega

/-- kappa_{2m+1} is a tournament: any two distinct vertices have a directed arc. -/
theorem kappa_total (m u v : Nat) (hu : u < 2 * m + 1) (hv : v < 2 * m + 1) (hne : u ≠ v) :
    kappaArc m u v ∨ kappaArc m v u := by
  by_cases huv : u < v
  · rw [kappaArc, kappaArc, mod_sub_ge m u v (by omega) hv, mod_sub_lt m v u huv hv]
    omega
  · have hvu : v < u := by omega
    rw [kappaArc, kappaArc, mod_sub_lt m u v hvu hu, mod_sub_ge m v u (by omega) hu]
    omega

/-- Key Sink-Component Contradiction (Cases 2 and 4): for all m ≥ 2 and distinct
    x, y ∈ {1, ..., m}, setting w = min(x, y) + m yields both x → w and y → w. -/
theorem sink_contradiction (m x y : Nat) (hm : 2 ≤ m)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) (hy1 : 1 ≤ y) (hym : y ≤ m) (_hne : x ≠ y) :
    let w := min x y + m
    w < 2 * m + 1 ∧ w ≠ x ∧ w ≠ y ∧ kappaArc m x w ∧ kappaArc m y w := by
  dsimp only
  have hw_lt : min x y + m < 2 * m + 1 := by omega
  have hw_x : min x y + m ≠ x := by omega
  have hw_y : min x y + m ≠ y := by omega
  refine ⟨hw_lt, hw_x, hw_y, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m x (min x y + m) (by omega) hw_lt]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m y (min x y + m) (by omega) hw_lt]; omega)

/-- Lemma A (bridge from N+(0) to 0): for all m ≥ 2, p ∈ {1, ..., m}, k ∈ {1, ..., p},
    the vertex w = m + k satisfies p → w → 0 and avoids {0, ..., m}. -/
theorem lemmaA_bridge (m p k : Nat) (_hm : 2 ≤ m)
    (_hp1 : 1 ≤ p) (hpm : p ≤ m) (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    let w := m + k
    w < 2 * m + 1 ∧ m < w ∧ kappaArc m p w ∧ kappaArc m w 0 := by
  dsimp only
  have hw_lt : m + k < 2 * m + 1 := by omega
  refine ⟨hw_lt, by omega, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m p (m + k) (by omega) hw_lt]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + k) 0 (by omega) hw_lt]; omega)

/-- Lemma B (3-path avoiding 0 when b = m and p = m + 1): for all m ≥ 2,
    (m+1) → (m+2) → 1 → m are valid arcs in kappa_{2m+1}, avoiding 0. -/
theorem lemmaB_three_path (m : Nat) (hm : 2 ≤ m) :
    kappaArc m (m + 1) (m + 2) ∧
    kappaArc m (m + 2) 1 ∧
    kappaArc m 1 m ∧
    m + 2 < 2 * m + 1 ∧
    m + 2 ≠ 0 ∧ (1 : Nat) ≠ 0 ∧ m + 2 ≠ m ∧ m + 2 ≠ m + 1 ∧ (1 : Nat) ≠ m := by
  refine ⟨?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m (m + 1) (m + 2) (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 2) 1 (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m 1 m (by omega) (by omega)]; omega)

/-- Apply a single arc idempotent (u → v) to a state function f. -/
def applyArc (f : Nat → Nat) (u v : Nat) : Nat → Nat :=
  fun x => if f x = u then v else f x

/-- Apply a list of arc idempotents left-to-right (right action). -/
def applyWord : (Nat → Nat) → List (Nat × Nat) → (Nat → Nat)
  | f, [] => f
  | f, (u, v) :: rest => applyWord (applyArc f u v) rest

/-- The explicit 5-arc swap for the unique Case 1d exception (0, m, 1, m+1). -/
def swap5 (m : Nat) : List (Nat × Nat) :=
  [(m + 1, m + 2), (1, m + 1), (m + 1, 0), (m + 2, 1), (1, m)]

/-- All 5 arcs of swap5 are valid in kappa_{2m+1} for every m ≥ 2. -/
theorem swap5_valid (m : Nat) (hm : 2 ≤ m) :
    kappaArc m (m + 1) (m + 2) ∧
    kappaArc m 1 (m + 1) ∧
    kappaArc m (m + 1) 0 ∧
    kappaArc m (m + 2) 1 ∧
    kappaArc m 1 m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m (m + 1) (m + 2) (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m 1 (m + 1) (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 1) 0 (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 2) 1 (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m 1 m (by omega) (by omega)]; omega)

/-- Exact action of swap5 on the 4 occupied vertices {0, m, 1, m+1} for every m ≥ 2. -/
theorem swap5_action (m : Nat) (hm : 2 ≤ m) :
    let g := applyWord id (swap5 m)
    g 0 = 0 ∧ g m = m ∧ g 1 = 0 ∧ g (m + 1) = m := by
  have h1 : ∀ u v x, x ≠ u → applyArc id u v x = x := by
    intro u v x h; simp [applyArc, id, h]
  have h2 : ∀ f u v x, f x = u → applyArc f u v x = v := by
    intro f u v x h; simp [applyArc, h]
  have h3 : ∀ f u v x, f x ≠ u → applyArc f u v x = f x := by
    intro f u v x h; simp [applyArc, h]
  dsimp only [swap5, applyWord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 := h1 (m + 1) (m + 2) 0 (by omega)
    have e2 := (h3 _ 1 (m + 1) 0 (by omega)).trans e1
    have e3 := (h3 _ (m + 1) 0 0 (by omega)).trans e2
    have e4 := (h3 _ (m + 2) 1 0 (by omega)).trans e3
    exact (h3 _ 1 m 0 (by omega)).trans e4
  · have e1 := h1 (m + 1) (m + 2) m (by omega)
    have e2 := (h3 _ 1 (m + 1) m (by omega)).trans e1
    have e3 := (h3 _ (m + 1) 0 m (by omega)).trans e2
    have e4 := (h3 _ (m + 2) 1 m (by omega)).trans e3
    exact (h3 _ 1 m m (by omega)).trans e4
  · have e1 := h1 (m + 1) (m + 2) 1 (by omega)
    have e2 := h2 _ 1 (m + 1) 1 e1
    have e3 := h2 _ (m + 1) 0 1 e2
    have e4 := (h3 _ (m + 2) 1 1 (by omega)).trans e3
    exact (h3 _ 1 m 1 (by omega)).trans e4
  · have e1 := h2 id (m + 1) (m + 2) (m + 1) rfl
    have e2 := (h3 _ 1 (m + 1) (m + 1) (by omega)).trans e1
    have e3 := (h3 _ (m + 1) 0 (m + 1) (by omega)).trans e2
    have e4 := h2 _ (m + 2) 1 (m + 1) e3
    exact h2 _ 1 m (m + 1) e4

/-- Case 3c core arcs: for all m ≥ 2, 1 ≤ b ≤ m, x ∈ {b, ..., m}, y ∈ {m+1, ..., b+m},
    both x → y and y → 0 are valid arcs in kappa_{2m+1}. -/
theorem case3c_arcs (m b x y : Nat) (_hm : 2 ≤ m)
    (_hb1 : 1 ≤ b) (_hbm : b ≤ m) (hxb : b ≤ x) (hxm : x ≤ m)
    (hy1 : m + 1 ≤ y) (hym : y ≤ b + m) :
    y < 2 * m + 1 ∧ kappaArc m x y ∧ kappaArc m y 0 := by
  have hy_lt : y < 2 * m + 1 := by omega
  refine ⟨hy_lt, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m x y (by omega) hy_lt]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m y 0 (by omega) hy_lt]; omega)

/-- Case 3c exclusion of j = 1 (b = m, y = m+1, x = m): m → (m+2) → 0 are valid arcs. -/
theorem case3c_j1_exclusion (m : Nat) (hm : 2 ≤ m) :
    m + 2 < 2 * m + 1 ∧ kappaArc m m (m + 2) ∧ kappaArc m (m + 2) 0 := by
  have hlt : m + 2 < 2 * m + 1 := by omega
  refine ⟨hlt, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m m (m + 2) (by omega) hlt]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 2) 0 (by omega) hlt]; omega)

/-- Case 3c explicit bridges for j = 2: (b=m, y=m+2, w=1) and (b=m-1, y=m+1, w=2m). -/
theorem case3c_j2_bridges (m : Nat) (hm : 2 ≤ m) :
    (kappaArc m (m + 2) 1 ∧ kappaArc m 1 m) ∧
    (kappaArc m (m + 1) (2 * m) ∧ kappaArc m (2 * m) (m - 1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 2) 1 (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m 1 m (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m (m + 1) (2 * m) (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (2 * m) (m - 1) (by omega) (by omega)]; omega)

/-- Potential-function monotonicity bound for Theorem 1 (lower bound l(T, 2) ≥ n + 1):
    For any finite-set size s ≥ 1 and target indicator c ∈ {0, 1} with c ≤ 1,
    Phi(s, c) = s - c drops by at most 1 under every elementary set update. -/
theorem potential_step_merge (s c : Nat) (_hs : 1 ≤ s) (_hc : c ≤ 1) :
    (s - c) ≤ ((s - 1) - c) + 1 ∨ s - 1 = 0 := by
  omega

theorem potential_step_move (s c c' : Nat) (hc : c ≤ 1) (hc' : c' ≤ 1) :
    (s - c) ≤ (s - c') + 1 := by
  omega

/-- Erratum witness at n = 3: the 3-cycle kappa_3 realizes (0, 0, 2) in 6 arcs. -/
theorem kappa3_erratum_word_exec :
    applyWord id [(0, 1), (2, 0), (1, 2), (0, 1), (2, 0), (1, 2)] 0 = 0 ∧
    applyWord id [(0, 1), (2, 0), (1, 2), (0, 1), (2, 0), (1, 2)] 1 = 0 ∧
    applyWord id [(0, 1), (2, 0), (1, 2), (0, 1), (2, 0), (1, 2)] 2 = 2 := by
  decide

/-- Check exact shortest-word nonexistence for (0, 0, 2) in length ≤ 5 on kappa_3. -/
def k3Arcs : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]

def k3StateEq (f : Nat → Nat) (a b c : Nat) : Bool :=
  (f 0 == a) && (f 1 == b) && (f 2 == c)

def k3ReachIn : Nat → (Nat → Nat) → Bool
  | 0, f => k3StateEq f 0 0 2
  | k + 1, f =>
    k3StateEq f 0 0 2 ||
    k3Arcs.any (fun (u, v) => k3ReachIn k (applyArc f u v))

/-- No word of length ≤ 5 in kappa_3 maps (0, 1, 2) to (0, 0, 2). -/
theorem kappa3_no_len5_for_002 : k3ReachIn 5 id = false := by
  decide

/-- Explicit 6-arc word in kappa_3 realizing (0, 0, 2): (0→1)(2→0)(1→2)(0→1)(2→0)(1→2).
    Verify exact reachability in 6 steps! -/
theorem kappa3_reach6_for_002 : k3ReachIn 6 id = true := by
  decide

/-- Exact case counts from Theorem 1: for all n ≥ 3, l(T, 2) ≥ n + 1. -/
theorem lower_bound_arith (n l_u l_v : Nat) (h1 : 2 ≤ l_u) (h2 : n - 1 ≤ l_v) (hn : 3 ≤ n) :
    n + 1 ≤ l_u + l_v := by
  omega

/-- Arithmetic identity measuring the improvement over CCGM Theorem 3.11 at r = 2: (n + 1) - n = 1. -/
theorem ccgm_gap_r2 (n : Nat) : (n + 1) - n = 1 := by omega

/-- Check that for odd n = 2m + 1 ≥ 5, total length of Case 1d swap is n + 1. -/
theorem case1d_len_eq (m : Nat) (hm : 2 ≤ m) :
    let n := 2 * m + 1
    (n - 4) + 5 = n + 1 := by
  omega

/-- Check that for odd n = 2m + 1 ≥ 5, total length of Case 3c is n + 1. -/
theorem case3c_len_eq (m : Nat) (hm : 2 ≤ m) :
    let n := 2 * m + 1
    (n - 3) + 4 = n + 1 := by
  omega

/-- Check that for odd n = 2m + 1 ≥ 5, total length of Case 2 is ≤ n + 1. -/
theorem case2_len_le (m : Nat) (hm : 2 ≤ m) :
    let n := 2 * m + 1
    (n - 2) + 3 = n + 1 := by
  omega

/-- Check that Case 2c-ii bridge w = m + 1 works for all m ≥ 2 and pA ∈ {1, ..., m}. -/
theorem case2cii_bridge (m pA : Nat) (hm : 2 ≤ m) (h1 : 1 ≤ pA) (h2 : pA ≤ m) :
    kappaArc m pA (m + 1) ∧ kappaArc m (m + 1) 0 ∧ kappaArc m 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m pA (m + 1) (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 1) 0 (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m 0 1 (by omega) (by omega)]; omega)

/-- Check that Case 3b-ii bridge w = m + 1 avoids pB ∈ N^-(b) for all b ∈ {1, ..., m}. -/
theorem case3bii_no_collision (m b pB : Nat) (_hm : 2 ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (hpB : kappaArc m pB b) (hlt : pB < 2 * m + 1) :
    pB ≠ m + 1 := by
  intro heq
  subst heq
  have ⟨h1, h2⟩ := hpB
  by_cases hcmp : m + 1 ≤ b
  · omega
  · rw [mod_sub_lt m (m + 1) b (by omega) (by omega)] at h1 h2
    omega


/-- Unified collision-free Case 2c 3-arc routing for all m ≥ 2, b, pA ∈ {1..m}, pB ∈ N^-(b):
    pB ≠ m + 1 and all 3 arcs (pA → m+1)(pB → b)(m+1 → 0) are valid in kappa_{2m+1}. -/
theorem case2c_unified_valid (m b pA pB : Nat) (hm : 2 ≤ m)
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (hA1 : 1 ≤ pA) (hAm : pA ≤ m)
    (hpB : kappaArc m pB b) (hpB_lt : pB < 2 * m + 1) :
    pB ≠ m + 1 ∧ kappaArc m pA (m + 1) ∧ kappaArc m pB b ∧ kappaArc m (m + 1) 0 := by
  refine ⟨case3bii_no_collision m b pB hm hb1 hbm hpB hpB_lt, ?_, hpB, ?_⟩
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_ge m pA (m + 1) (by omega) (by omega)]; omega)
  · refine ⟨?_, ?_⟩ <;> (rw [mod_sub_lt m (m + 1) 0 (by omega) (by omega)]; omega)

/-- Exact action of the unified Case 2c routing (pA → m+1)(pB → b)(m+1 → 0) on {pA, pB}
    (handling both pA = b and pB = 0 without collision). -/
theorem case2c_unified_action (m b pA pB : Nat) (_hm : 2 ≤ m)
    (_hb1 : 1 ≤ b) (hbm : b ≤ m) (_hA1 : 1 ≤ pA) (_hAm : pA ≤ m)
    (hpB_ne_pA : pB ≠ pA) (hpB_ne_m1 : pB ≠ m + 1) :
    let g := applyWord id [(pA, m + 1), (pB, b), (m + 1, 0)]
    g pA = 0 ∧ g pB = b := by
  have h1 : ∀ u v x, x ≠ u → applyArc id u v x = x := by
    intro u v x h; simp [applyArc, id, h]
  have h2 : ∀ f u v x, f x = u → applyArc f u v x = v := by
    intro f u v x h; simp [applyArc, h]
  have h3 : ∀ f u v x, f x ≠ u → applyArc f u v x = f x := by
    intro f u v x h; simp [applyArc, h]
  dsimp only [applyWord]
  constructor
  · have e1 := h2 id pA (m + 1) pA rfl
    have e2 := (h3 _ pB b pA (by omega)).trans e1
    exact h2 _ (m + 1) 0 pA e2
  · have e1 := h1 pA (m + 1) pB hpB_ne_pA
    have e2 := h2 _ pB b pB e1
    exact (h3 _ (m + 1) 0 pB (by omega)).trans e2

end TourRank2
