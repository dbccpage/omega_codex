import Gln.GaussianModel.RankTwo.Multipliers.Tails.ExtremalSubmodules
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv
open scoped Pointwise

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {N A M B D E X X' Y P W K a b : Ω.Sub Unit} {S T U : Set Site} {ε η α β : ℝ} {𝒳 : Set (Sys Ω)} {d : ℕ}

theorem exc_le_add_of_le_sup {D₁ D₂ : Ω.Sub Unit} (X Z : Ω.Sub Unit) (l : D₁ ≤ D ⊔ Z) (l' : D₂ ≤ D) : exc X D ≤ exc X D₁ + exc Z D₂ :=
  (excess_le_excess_sup_add₂ X Z D).trans (add_le_add (excess_mono₃ le_rfl l) (excess_mono₃ le_rfl l'))

theorem Triv.mul (x : Triv k a N A) (y : Triv k b M B) (i : Indep (a.prod A) (b.prod B) := by apart) (j : Indep a b := by apart) :
    Triv k (a ⊓ b) (N ⊓ M) (A ⊔ B) := ⟨k.inf x.mem y.mem, inf_le_inf x.le y.le, by rw [Cut.excess_inf_sup_of_indep i, x.eq, y.eq, j.rk_inf]⟩

structure Matrices (k : SubField Ω) (𝒳 : Set (Sys Ω)) (S U : Set Site) (α β : ℝ) (N A P M B b W K Y : Ω.Sub Unit) : Prop where
  sites : ∃ T T' : Set Site, U.Countable ∧ S ⊆ U ∧ T ⊆ U \ S ∧ T' ⊆ U \ (S ∪ T) ∧ On S N ∧ On S A ∧ On T M ∧ On T B ∧ On T b ∧ On T' W ∧ On T' K ∧
    On (U \ (T ∪ T')) P ∧ On (U \ S) Y
  first : ∃ a, Basis k a N A ∧ On S a
  second : Basis k b M B
  left : Triv k P N A
  right : Triv k Y (M ⊓ W) B
  const : k W
  mem : sys N A ∈ 𝒳 ∧ sys M B ∈ 𝒳 ∧ sys (M ⊓ W) B ∈ 𝒳
  nonneg : 0 ≤ α ∧ 0 ≤ β
  le_right : exc M B * (α * rk W + rk W - exc W K) ≤ rk Y
  le_left : (α + β) * (exc N A * rk W) ≤ rk P * exc W K

namespace Pt
variable {p : Pt k F}

theorem Stable.excess_le_of_stable_of_deep (s : p.Stable η 𝒳 S N A X) (h : p.Deep ε 𝒳 d) (n : sys N A ∈ 𝒳) (i : sys D E ∈ 𝒳) (x : Basis k a D E) (y : Basis k b D E)
    (l : X ≤ p.part ⊓ N) (sub : p.sites ⊆ S := by apart) (oN : On (S \ p.sites) N := by apart) (oA : On (S \ p.sites) A := by apart)
    (oX : On S X := by apart) (oD : On Sᶜ D := by apart) (oE : On Sᶜ E := by apart) (oa : On Sᶜ a := by apart) (ob : On Sᶜ b := by apart) :
    exc (X ⊓ a) (p.value (N ⊓ D) (A ⊔ E) ⊔ X ⊓ b) ≤ (η + 2 * ε) * (p.mass * (exc N A * exc D E)) := by
  have lo := (h.gen n).inj (h.two n i) (h.gen i).source (h.gen i).kernel y.toTriv l bot_le S
  simp only [bot_inf_eq, sup_bot_eq, y.rk] at lo
  linarith [s i x y oD oE oa ob, exc_sup_left_eq_add (X ⊓ a) (X ⊓ b) (p.value (N ⊓ D) (A ⊔ E))]

theorem Deep.le_image_stable (h : p.Deep ε 𝒳 d) (e0 : 0 ≤ ε) (m : Matrices k 𝒳 S U α β N A P M B b W K Y) (j : Disjoint p.sites U) (l : X ≤ p.part ⊓ N)
    (l' : X' ≤ p.part) (oX : On (p.sites ∪ S) X) (oX' : On p.sites X') (s : p.Stable η 𝒳 (p.sites ∪ S) N A X) (s' : p.Stable η 𝒳 p.sites ⊤ ⊥ X') :
    exc M B * rk W * (α * exc X (p.value N A) + β * exc N A * exc X' (p.value ⊤ ⊥) - (3 * η + 10 * ε) * p.mass * exc N A) ≤
      exc (X ⊓ Y ⊔ X' ⊓ (P ⊓ b ⊓ W)) (p.value (N ⊓ M) (A ⊔ B) ⊔ K) := by
  obtain ⟨⟨T, T', u, sub, subT, subT', _, _, _, _, _, _, _, _, _⟩, ⟨a, x, _⟩, y, tP, tY, kW, ⟨iN, iM, iW⟩, ⟨α0, -⟩, right, left⟩ := m
  have ⟨kN, fA, rN⟩ := Sys.over_sys.1 (h.gen iN).over
  have ⟨kM, fB, rM⟩ := Sys.over_sys.1 (h.gen iM).over
  obtain ⟨P', bP, -, -, _⟩ := p.exists_basis_ge tP kN fA
    (p.countable.union ((u.mono (subT.trans Set.sdiff_subset)).union (u.mono (subT'.trans Set.sdiff_subset))))
  obtain ⟨Y', bY, -, rY, _⟩ := p.exists_basis_ge tY (k.inf kM kW) fB (p.countable.union (u.mono sub))
  have rW : exc (M ⊓ W) B = _ := Cut.excess_inf_of_indep (by apart) (by apart)
  have bW : Basis k (b ⊓ W) (M ⊓ W) B := ⟨by simpa using y.toTriv.mul (B := ⊥) ⟨kW, le_rfl, excess_bot₂ W⟩, by rw [rW, Indep.rk_inf (by apart), y.rk]⟩
  have h₁ := s.excess_le_of_stable_of_deep h iN iW bW bY l
  have h₂ := s'.excess_le_of_stable_of_deep h h.one_mem iW bY bW (le_inf l' le_top)
  have h₃ := s'.excess_le_of_stable_of_deep h h.one_mem iN bP x (le_inf l' le_top)
  simp only [top_inf_eq, bot_sup_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, rW] at h₁ h₂ h₃ rY
  have v₁ : p.value (N ⊓ (M ⊓ W)) (A ⊔ B) ≤ p.value (N ⊓ M) (A ⊔ B) :=
    p.value_mono (by member p) (by member p) (by member p) (by member p) (by apart) (by apart) (inf_le_inf_left _ inf_le_left) inf_le_right
  have v₂ := p.value_le (k.inf kM kW) fB kN fA x.le
  rw [inf_comm _ N, sup_comm B] at v₂
  have i₁ := (h.gen iN).inj (h.two iN iM) kM fB y.toTriv l (inf_le_inf l' x.le) (p.sites ∪ S)
  have i₂ := (h.gen h.one_mem).inj_one (M := N ⊓ M) (B := A ⊔ B) (by rw [← Cut.sys_mul (by apart)]; exact h.two iN iM) (tP.mul y.toTriv) l' bot_le
  rw [Indep.rk_inf (by apart), Cut.excess_inf_sup_of_indep (N := N) (by apart)] at i₂
  simp only [bot_inf_eq, sup_bot_eq, y.rk] at i₁ i₂
  have t₂ : exc (X' ⊓ a ⊓ Y') (p.value (N ⊓ M) (A ⊔ B) ⊔ X' ⊓ a ⊓ b) ≤ rk a * exc (X' ⊓ (Y ⊔ Y')) (p.value (M ⊓ W) B ⊔ X' ⊓ (b ⊓ W)) :=
    excess_tensor_le (by apart) (by apart) (by order) (by rw [Indep.sup_inf (by apart) (by apart)]; exact sup_le_sup (v₂.trans v₁) (by order))
  have up {Z c} (lc : c ≤ M) (_ : Indep Z c) (_ : On (p.sites ∪ S)ᶜ c) :
      exc (Z ⊓ c) (p.value (N ⊓ M) (A ⊔ B) ⊔ X' ⊓ a ⊓ c) ≤ rk c * exc Z (p.value N A ⊔ X' ⊓ a) :=
    excess_tensor_le ‹_› (by apart) le_rfl (by rw [Indep.sup_inf (by apart) (by apart)]; exact sup_le_sup_right (p.value_le kN fA kM fB lc) _)
  have t₃ := up (Z := X' ⊓ (P ⊔ P')) (c := b ⊓ W) (inf_le_of_left_le y.le) (by apart) (by apart)
  have t₄ := up (Z := X) (c := Y') (le_sup_right.trans (bY.le.trans inf_le_left)) (by apart) (by apart)
  have t₅ : exc (X' ⊓ a) (p.value N A) ≤ rk a * exc X' (p.value ⊤ ⊥) := excess_tensor_le (by apart) (by apart) le_rfl (p.value_one_le kN fA x.le)
  have e₁ : exc (X ⊓ b ⊓ W) (p.value (N ⊓ M) (A ⊔ B) ⊔ X' ⊓ a ⊓ b ⊔ K) = _ := Cut.excess_inf_sup_of_indep (by apart)
  have e₂ : exc (X' ⊓ (P ⊓ b) ⊓ W) (p.value (N ⊓ M) (A ⊔ B) ⊔ K) = _ := Cut.excess_inf_sup_of_indep (by apart)
  rw [Indep.inf_sup (R := X) (by apart) (by apart)] at h₁
  rw [inf_assoc _ _ W] at e₁ e₂
  rw [x.rk] at t₂ t₅
  rw [bW.rk, rW] at t₃
  have μ0 := p.mass_pos
  clear * - h₁ h₂ h₃ v₁ i₁ i₂ t₂ t₃ t₄ t₅ e₁ e₂ rN rM rY right left α0 e0 μ0
  generalize p.value (N ⊓ M) (A ⊔ B) = V at *
  have c₁ := exc_le_add_of_le_sup (D := V ⊔ X' ⊓ a ⊓ b ⊔ K) (X ⊓ (b ⊓ W)) (X ⊓ Y ⊔ X ⊓ Y') (sup_le_sup_right (le_sup_of_le_left (le_sup_of_le_left v₁)) _) le_rfl
  have c₂ := excess_sup_le₂ (X ⊓ Y) (X ⊓ Y') (V ⊔ X' ⊓ a ⊓ b ⊔ K)
  have c₃ := exc_le_add_of_le_sup (D := V ⊔ X' ⊓ a ⊓ b ⊔ K) (D₁ := V ⊔ X' ⊓ a ⊓ Y') (X ⊓ Y') (X' ⊓ a ⊓ Y') (by order) le_sup_left
  have c₄ := exc_le_add_of_le_sup (D := V ⊔ X' ⊓ a ⊓ b ⊔ K) (D₁ := V ⊔ K ⊔ X' ⊓ (P ⊓ b ⊓ W)) (D₂ := V ⊔ X' ⊓ a ⊓ (b ⊓ W)) (X ⊓ Y)
    (X' ⊓ (P ⊔ P') ⊓ (b ⊓ W)) (by order) (by order)
  have c₅ := (excess_le_excess_sup_add₂ X (X' ⊓ a) (p.value N A)).trans (add_le_add le_rfl t₅)
  have w0 := rk_nonneg W
  rw [exc_sup_left_eq_add]
  have := exc_nonneg W K
  have := exc_nonneg X (p.value N A ⊔ X' ⊓ a)
  have := exc_nonneg X' (p.value ⊤ ⊥)
  rw [rY] at t₄
  linear_combination c₁ + c₂ + c₃ + c₄ + h₁ + t₂ + t₃ + t₄ - e₁ - e₂ + exc N A * h₂ + exc M B * rk W * h₃ + exc W K * (i₁ + i₂) +
    4 * ε * p.mass * exc N A * exc M B * excess_le_rk₂ W K + exc X (p.value N A ⊔ X' ⊓ a) * right + exc M B * (rk W * α * c₅ + exc X' (p.value ⊤ ⊥) * left)

theorem Deep.le_image (h : p.Deep ε 𝒳 d) (η0 : 0 < η) (η1 : η ≤ 1) (e0 : 0 ≤ ε) (small : 1000 * ε ≤ η ^ 3) (deep : 64 ≤ d * η ^ 3)
    (m : Matrices k 𝒳 S U α β N A P M B b W K Y) (j : Disjoint p.sites U) (l : X ≤ p.part ⊓ N) (l' : X' ≤ p.part) (oX : On (p.sites ∪ S) X) (oX' : On p.sites X') :
    α * p.share N A X + β * p.share ⊤ ⊥ X' - 4 * η - 16 * η ≤
      exc (X ⊓ Y ⊔ X' ⊓ (P ⊓ b ⊓ W)) (p.value (N ⊓ M) (A ⊔ B) ⊔ K) / (p.mass * (exc N A * exc M B * rk W)) := by
  have ⟨⟨T, T', u, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, y, tP, tY, kW, ⟨iN, iM, iW⟩, ⟨α0, β0⟩, _, left⟩ := m
  have rN := (h.gen iN).pos
  have ⟨kM, fB, rM⟩ := Sys.over_sys.1 (h.gen iM).over
  have rW : 0 < rk W := pos_of_mul_pos_right ((h.gen iW).pos.trans_eq (Cut.excess_inf_of_indep (by apart) (by apart))) rM.le
  have one : α + β ≤ 1 := (mul_le_iff_le_one_left (mul_pos rN rW)).1 <|
    left.trans (mul_le_mul (tP.eq ▸ excess_mono₃ tP.le le_rfl) (excess_le_rk₂ ..) (exc_nonneg ..) rN.le)
  refine h.le_of_stable (by linarith) η0 η1 e0 small deep ⟨α0, by linarith⟩ ⟨β0, by linarith⟩ (by positivity) iN kM fB (tY.le.trans inf_le_left)
    (inf_le_of_left_le (inf_le_inf tP.le y.le)) u (by and_intros <;> apart) (fun q d X X' h j l l' oX oX' s s' => ?_) j l l' oX oX'
  have := q.mass_pos
  grw [← h.le_image_stable e0 m j l l' oX oX' s s', show 3 * η + 10 * ε ≤ 4 * η by linarith [pow_le_of_le_one η0.le η1 three_ne_zero]]
  refine le_of_eq ?_
  simp only [share, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one]
  field_simp

variable [Complete Ω] (p) (e : PartialFieldEmb F L)

omit [Complete Ω] in
theorem _root_.RankTwoForms.Tails.on_emb (x : F X) : On S (e X) ↔ On S X :=
  have h (g) : perm g (e X) = e X ↔ perm g X = X := by
    rw [← e.map_perm g x, le_antisymm_iff, le_antisymm_iff, e.le_iff (F.perm_mem g x) x, e.le_iff x (F.perm_mem g x)]
  by simp only [On, h]

open Classical in
@[simps sites part mass] def map : Pt (e.restrict p.le).range e.range where
  le := fun _ _ _ ⟨X, x, h⟩ => ⟨X, p.le x, h⟩
  splits := by
    rintro _ _ ⟨N, n, rfl⟩ ⟨A, f, rfl⟩
    obtain ⟨a, m, d, s⟩ := p.splits n f
    refine ⟨e a, ⟨a, m, rfl⟩, ?_, ?_⟩
    · rw [← e.map_inf f (p.le m), d, e.map_bot]
    · change e A ⊓ e N ⊔ e a = e N
      rw [← e.map_inf f (p.le n), ← e.map_sup (F.inf f (p.le n)) (p.le m), s]
  sites := p.sites
  countable := p.countable
  part := e p.part
  mass := p.mass
  value N A := if (e.restrict p.le).range N ∧ e.range A then e (p.value (e.symm N) (e.symm A)) else ⊥
  mass_pos := p.mass_pos
  part_mem := ⟨_, p.part_mem, rfl⟩
  on_part := (on_emb e (p.le p.part_mem)).2 p.on_part
  value_mem {N A} n a := by
    rw [ite_eq_left ⟨n, a⟩]
    obtain ⟨N, n, rfl : e N = _⟩ := n
    exact e.range_self (p.value_mem (by rwa [e.symm_apply_apply (p.le n)]) (e.symm_mem a))
  on_value {S N A} o o' := by
    split_ifs with h
    · obtain ⟨⟨N, n, rfl : e N = _⟩, A, a, rfl : e A = _⟩ := h
      rw [e.symm_apply_apply (p.le n), e.symm_apply_apply a, on_emb e (p.value_mem n a)]
      exact p.on_value ((on_emb e (p.le n)).1 o) ((on_emb e a).1 o')
    · exact Class.bot _
  value_perm {N A g} x y h := by
    rw [ite_eq_left ⟨SubField.perm_mem _ g x, SubField.perm_mem _ g y⟩, ite_eq_left ⟨x, y⟩]
    obtain ⟨⟨N, n, rfl : e N = _⟩, A, a, rfl : e A = _⟩ := And.intro x y
    rw [e.symm.map_perm g (e.range_self (p.le n)), e.symm.map_perm g (e.range_self a), e.symm_apply_apply (p.le n), e.symm_apply_apply a,
      p.value_perm n a h, e.map_perm g (p.value_mem n a)]
  value_mono {N A N' A'} x y x' y' o o' l l' := by
    rw [ite_eq_left ⟨x, y⟩, ite_eq_left ⟨x', y'⟩]
    obtain ⟨⟨N, n, rfl : e N = _⟩, A, a, rfl : e A = _⟩ := And.intro x y
    obtain ⟨⟨N', n', rfl : e N' = _⟩, A', a', rfl : e A' = _⟩ := And.intro x' y'
    simp only [e.symm_apply_apply, p.le n, p.le n', a, a', e.le_iff (p.value_mem n a) (p.value_mem n' a')]
    rw [← e.map_inf (p.le n) a, e.le_iff (F.inf (p.le n) a) a'] at l'
    exact p.value_mono n a n' a' ((on_emb e (p.le n)).1 o) ((on_emb e a).1 o') ((e.le_iff (p.le n) (p.le n')).1 l) l'
  value_const {N A Q} x y z o i j := by
    rw [ite_eq_left ⟨x, y⟩, ite_eq_left ⟨Class.inf _ x z, y⟩]
    obtain ⟨⟨N, n, rfl : e N = _⟩, ⟨A, a, rfl : e A = _⟩, Q, q, rfl : e Q = _⟩ := And.intro x (And.intro y z)
    rw [← e.map_inf (p.le n) (p.le q), e.symm_apply_apply (p.le (k.inf n q)), e.symm_apply_apply (p.le n), e.symm_apply_apply a,
      ← e.map_inf (p.value_mem n a) (p.le q), e.le_iff (F.inf (p.value_mem n a) (p.le q)) (p.value_mem (k.inf n q) a)]
    simp only [Indep, on_emb e (p.le n), on_emb e (p.le q), on_emb e a] at o i j
    exact p.value_const n a q o i j

theorem map_value (n : k N) (a : F A) : (p.map e).value (e N) (e A) = e (p.value N A) :=
  (ite_eq_left ⟨⟨N, n, rfl⟩, e.range_self a⟩).trans (by rw [e.symm_apply_apply (p.le n), e.symm_apply_apply a])

variable {p}

theorem Gen.map {X} (h : p.Gen ε X) : (p.map e).Gen ε (X.map e.toPPoint) := by
  refine ⟨h.over.map e p.le (fun K m => ⟨K, m, rfl⟩) fun _ => e.range_self, ?_⟩
  rintro N' A' _ eq oN oA oC ⟨C, c, rfl : e C = _⟩ l
  obtain ⟨N, A, rfl, rfl, rfl⟩ : ∃ N A, sys N A = X ∧ e N = N' ∧ e A = A' := by
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq.symm
    exact ⟨_, _, by simp, e.map_perm g (p.le h.over.source), e.map_perm g h.over.kernel⟩
  have ⟨n, a, _⟩ := Sys.over_sys.1 h.over
  rw [map_value p e n a, map_part, ← e.map_inf (by member p) (p.le c), e.exc_apply_apply (p.le (k.inf p.part_mem c)) (by member p), e.exc_apply_apply (p.le c) a, e.exc_apply_apply (p.le n) a]
  exact h.share rfl ((on_emb e (p.le n)).1 oN) ((on_emb e a).1 oA) ((on_emb e (p.le c)).1 oC) c ((e.le_iff (p.le c) (p.le n)).1 l)

theorem Deep.map (h : p.Deep ε 𝒳 d) : (p.map e).Deep ε (Sys.map e.toPPoint '' 𝒳) d := by
  have key (j : ℕ) : ∀ X ∈ (Sys.map e.toPPoint '' 𝒳) ^ j, ∃ Y ∈ 𝒳 ^ j, Y.Over k F ∧ Y.map e.toPPoint = X := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      rintro _ ⟨_, m, _, ⟨Z, z, rfl⟩, rfl⟩
      obtain ⟨Y, y, o, rfl⟩ := ih _ m
      exact ⟨_, Set.mul_mem_mul y z, o.mul (h.gen z).over, Sys.map_mul _ p.le o (h.gen z).over⟩
  exact ⟨⟨1, h.one_mem, by simp⟩, fun X m => let ⟨Y, y, _, eq⟩ := key _ X m; eq ▸ (h.all Y y).map e⟩

include p in
theorem _root_.RankTwoForms.Tails.Matrices.map (m : Matrices k 𝒳 S U α β N A P M B b W K Y) (n : k N) (f : F A) (kM : k M) (fB : F B) (fK : F K) :
    Matrices (e.restrict p.le).range (Sys.map e.toPPoint '' 𝒳) S U α β (e N) (e A) (e P) (e M) (e B) (e b) (e W) (e K) (e Y) := by
  obtain ⟨o, ⟨a, x, oa⟩, y, tP, tY, kW, ⟨iN, iM, iW⟩, pos, right, left⟩ := m
  have triv {a N A} (t : Triv k a N A) (n : k N) (f : F A) : Triv (e.restrict p.le).range (e a) (e N) (e A) :=
    ⟨⟨a, t.mem, rfl⟩, e.mono (p.le t.mem) (p.le n) t.le, by rw [e.exc_apply_apply (p.le t.mem) f, e.rk_eq (p.le t.mem), t.eq]⟩
  have basis {a N A} (t : Basis k a N A) (n : k N) (f : F A) : Basis (e.restrict p.le).range (e a) (e N) (e A) :=
    ⟨triv t.toTriv n f, by rw [e.exc_apply_apply (p.le n) f, e.rk_eq (p.le t.mem), t.rk]⟩
  have mem {N A} (i : sys N A ∈ 𝒳) (n : k N) (f : F A) : sys (e N) (e A) ∈ Sys.map e.toPPoint '' 𝒳 := ⟨_, i, Sys.map_sys _ (p.le n) f⟩
  have w := e.map_inf (p.le kM) (p.le kW)
  refine ⟨?_, ⟨_, basis x n f, (on_emb e (p.le x.mem)).2 oa⟩, basis y kM fB, triv tP n f, w ▸ triv tY (k.inf kM kW) fB, ⟨W, kW, rfl⟩,
    ⟨mem iN n f, mem iM kM fB, w ▸ mem iW (k.inf kM kW) fB⟩, pos, ?_, ?_⟩
  all_goals simpa only [on_emb, e.exc_apply_apply, e.rk_eq, p.le n, f, p.le kM, fB, p.le kW, fK, p.le y.mem, p.le tP.mem, p.le tY.mem]

end Pt
end RankTwoForms.Tails
