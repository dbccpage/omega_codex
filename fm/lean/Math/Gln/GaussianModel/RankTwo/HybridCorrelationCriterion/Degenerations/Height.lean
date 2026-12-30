import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.InductiveStep

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂ Multi Filter
variable {A₀ A : Multi} {n : ℕ} {base : A₀.Hom A} {β J : Type} {η Λ θ ε : ℝ}

theorem Ideals.rational_sys {u} (L : Ideals A u n J) (j) : (A.scaled u n).Rational (L.sys j) := by
  have e i : exc (L.source j i) (L.kernel i) = exc (L.whole i) (L.kernel i) := by
    rw [exc, exc, le_antisymm (sup_le_sup_right (L.le j i) _) (sup_le (L.generate j i) le_sup_right)]
  refine Varieties.Incl.rational (Varieties.incl_of_zero (.of_forall fun i => Sys.incl_sys (L.le j i) (by simp) (by simp [e]))) (L.rational.over.mono fun i h => ?_) L.rational
  exact Sys.over_sys.2 ⟨L.const j i, e i ▸ (Sys.over_sys.1 h).2⟩

namespace Tower
variable {lam α : ∀ j : Fin n, (A.S j).SystemClass₂} (T : Tower base lam β η Λ)

theorem level_of (h : ∀ j, j.1 = 0 → α j = lam j) (y) : T.curve base α (T.labels.test (base.upow T.𝒰) y) = T.height := by
  rw [← T.level y, T.curve_apply, T.curve_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  obtain z | p := j.1.eq_zero_or_pos
  · rw [h j z]
  · have z (γ) : dot γ ((A.upow T.𝒰).fibre T.u (fun i => (base.upow T.𝒰).sys (T.labels.sys y i)) j) = 0 := by
      rw [fibre_map (A := _) T.pos _ (T.labels.rational_sys y), T.idle y j p, map_zero, dot_zero_right]
    exact congrArg _ ((z _).trans (z _).symm)

variable [NeZero n]

theorem height_le [Fintype J] {L : Ideals _ T.u n J} {X : Sheaf n _ J} {W R} (m : ∀ j, L.sys j ∈ Set.range T.labels.sys) (x : X.Fits L (base.upow T.𝒰) W R)
    (c : T.curve base α ∈ curves _ T.u n) (h : ∀ j, j.1 = 0 → α j = lam j) : T.height ≤ T.curve base α ⟨_, Multi.id _, X.twisted L (base.upow T.𝒰)⟩ := by
  classical
  obtain ⟨ℓ, mono, e⟩ := exists_monotone c (Multi.id _)
  have := x.weak.gain mono (s := ∅) (v := T.height) fun j => by obtain ⟨y, m⟩ := m j; simp [e, ← m, ← T.level_of h y, Ideals.test]
  rwa [X.add_empty, sub_self, mul_nonneg_iff_of_pos_left x.pos, sub_nonneg, e] at this

theorem narrows_of_lowers (h : Lowers T.u (.range T.labels.sys) (base.upow T.𝒰) (base.upow T.𝒰) (fun X => θ * (T.curve base lam ⟨_, Multi.id _, X⟩ - T.height))
    fun X => T.curve base (fun j => if j.1 = 0 then lam j else (1, 0)) ⟨_, Multi.id _, X⟩ - T.height) : T.Narrows θ := by
  classical
  intro R c i
  obtain ⟨δ, h⟩ := h R c i
  refine ⟨δ, fun {J _ L X W y} m x p => ?_⟩
  have x' := (x.mono (Set.empty_union R).le).map δ T.top (Set.empty_disjoint R)
  have gain (s : Bool) : letI Y := X.map δ; letI t : Test _ n := ⟨_, Multi.id _, Y.twisted L (base.upow T.𝒰)⟩; Y.corank - (Y.add {j | y j p = s}).corank ≤
      Y.corank * (2⁻¹ * (T.curve base (fun j => if j.1 = 0 then lam j else (1, 0)) t + (if s then 1 else -1) * T.bit p t) - (T.height - 1) / 2) := by
    obtain ⟨ℓ, mono, e⟩ := exists_monotone (T.isCurve_bit p (if s then 1 else -1) (by cases s <;> simp)) (Multi.id _)
    refine (x'.weak.gain (ℓ := (2⁻¹ : ℝ) • ℓ) (v := (T.height - 1) / 2) (mono.const_mul (by simp)) fun j => ?_).trans (by rw [LinearMap.smul_apply, e]; rfl)
    have a := T.level_of (α := fun j => if j.1 = 0 then lam j else (1, 0)) (by simp +contextual) (y j); have b := T.gain p (y j)
    rw [Ideals.test] at a b
    simp only [LinearMap.smul_apply, e, m, Pi.add_apply, Pi.smul_apply, a, b, Finset.mem_filter_univ, smul_eq_mul]
    cases s <;> cases y j p <;> simp <;> linarith
  have a := gain true; have b := gain false; have h := mul_le_mul_of_nonneg_left (h (fun j => ⟨_, (m j).symm⟩) x) x'.pos.le
  refine (x'.width_le (y · p)).trans ?_
  rw [Fintype.sum_bool, ← x.corank_map δ]
  simp only [ite_true, Bool.false_eq_true, ite_false] at a b h
  linarith

end Tower

section
variable {k k' : Lin} [Tensor k] [Tensor k'] [Complete k] [Complete k'] {S : Surf k} {S' : Surf k'} {f : SitedFieldEmbedding k k'} {v t : ℝ} {i j : ℕ} {α lam : S.SystemClass₂}

structure Allowed (v : ℝ) (j i : ℕ) (α : S.SystemClass₂) : Prop where
  nef : Nef α ∧ ‖α‖ ≤ 2
  lt : i < j → dot α α = v
  eq : i = j → 1 / 2 ≤ dot α α
  gt : j < i → α = (1, 0)

theorem Allowed.cl (a : Allowed v j i α) (h : S.IsChange S' f) : Allowed v j i (h.cl α) :=
  ⟨⟨h.nef a.nef.1, by simpa [Prod.norm_def] using a.nef.2⟩, by simpa using a.lt, by simpa using a.eq, fun l => by simp [a.gt l, Prod.ext_iff]⟩

theorem allowed_self {D : S.Prim} (h : Nef (1 / 2, D)) (t : ℝ) (l : 3 / 4 ≤ t := by norm_num) (u : t ≤ 1 := by norm_num) : Allowed v j j ((fun _ => t), D) := by
  have d := h.norm_snd_le; have r := h.add (nef_rulings _ (a := fun _ => t - 1 / 2) fun _ => sub_nonneg.2 (by linarith))
  norm_num at d
  refine ⟨⟨by convert r using 1; simp [funext_iff], ?_⟩, by simp, fun _ => by rw [dot_self]; dsimp only; nlinarith [norm_nonneg D], by simp⟩
  simp only [Prod.norm_def, pi_norm_const, Real.norm_eq_abs]; grind

def row (lam α : S.SystemClass₂) (j i : ℕ) : S.SystemClass₂ := if i < j then lam else if i = j then α else (1, 0)

theorem Allowed.row (a : Allowed (dot lam lam) j j α) (l : Nef lam ∧ ‖lam‖ ≤ 2) (i) : Allowed (dot lam lam) j i (row lam α j i) := by
  unfold Hybrid.row; split_ifs with p q
  exacts [⟨l, by simp, by omega, by omega⟩, q ▸ a, ⟨⟨nef_rulings _ zero_le_one, by simp⟩, by omega, by omega, by simp⟩]

end

variable {K F : Ground} {e : K.Hom F} {Q : Residue e} {D : F.S.Prim} {high : ∀ j, F.Hom (A.ground j)} {lam : F.S.SystemClass₂}

variable (Q D) in
structure Seen where
  Q' : Residue e
  flags : Degeneration Q Q'
  Δ : F.S.Prim
  E : Q.N.S.Prim
  nef : Nef (1 / 2, Δ) ∧ Nef (1 / 2, E) ∧ Nef (1 / 2, D)
  far : Agree Q.far.change (Q.far.cl (1, D)) (Q.near.cl (1, E))
  near : Agree Q.near.change (Q.near.cl (1, E)) (Q.far.cl (1, Δ))
  blindClassesAgree : Agree Q'.near.change (Q'.far.cl (1, Δ)) (Q'.far.cl (1, 0))

variable (e base high n) in
def Isolated (j : ℕ) : Prop := ∃ v : View e base (high j), ∀ Q, ∀ i < n, i ≠ j →
  ∃ g : F.Hom ((v.N Q).ground i), ∀ α, (v.near Q).cl i (g.cl α) = (v.far Q).cl i ((high i).cl α)

namespace Tower
variable (T : Tower base (fun j : Fin n => (high j).cl lam) β η Λ) {j : ℕ}

theorem mem_curves {B : Multi} (g : A₀.Hom B) {α : ∀ i : Fin n, (B.S i).SystemClass₂} (m : j ∈ Set.Ioo 0 n) (a : ∀ i : Fin n, Allowed (dot lam lam) j i (α i)) :
    T.curve g α ∈ curves _ T.u n :=
  T.isCurve ⟨j, m.2⟩ g α m.1 (fun i => (a i).nef) (fun i l => ((a i).lt l).trans (IsChange.dot_cl ..).symm) ((a _).eq rfl) fun i => (a i).gt

abbrev «at» (j : ℕ) (α : F.S.SystemClass₂) (X : ℕ → Sys (MultiSurfaceFunctions n (A.upow T.𝒰).k)) : ℝ := T.curve base (fun i => (high i).cl (row lam α j i)) ⟨_, Multi.id _, X⟩

variable [NeZero n] (s : Seen Q D) (l : Nef lam ∧ ‖lam‖ ≤ 2)
include s l

omit [NeZero n] in
theorem curve_mem (near : ‖lam - (1, D)‖ ≤ 1 / 16) (two : 1 < n) : (T.curve base fun j => (high j).cl lam) ∈ curves _ T.u n := by
  refine T.mem_curves base (j := n - 1) ⟨by omega, by omega⟩ fun i => .cl ⟨l, by simp, fun _ => ?_, by omega⟩ _
  have a i : 15 / 16 ≤ lam.1 i := by
    have : |lam.1 i - 1| ≤ 1 / 16 := (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans near)
    grind
  have b : ‖lam.2 - D‖ ≤ 1 / 16 := (norm_snd_le _).trans near
  have d := s.nef.2.2.norm_snd_le
  norm_num at d
  rw [dot_self]; nlinarith [a 0, a 1, norm_le_insert' lam.2 D, norm_nonneg lam.2]

theorem lowers_at (m : j ∈ Set.Ioo 0 n) (h : Isolated n base e high j) (𝓛) : Lowers T.u 𝓛 (base.upow T.𝒰) (base.upow T.𝒰) (T.at j (1, D)) (T.at j (1, 0)) := by
  obtain ⟨v, h⟩ := h
  have c {D} (h : Nef (1 / 2, D)) := T.mem_curves base m fun i => ((allowed_self h 1).row l i).cl (high i).change
  have (i) (lt : i < n) : ∃ α, Allowed (dot lam lam) j i α ∧ Agree ((v.far Q).change i) ((v.far Q).cl i ((high i).cl (row lam (1, D) j i))) ((v.near Q).cl i α) ∧
      Agree ((v.near Q).change i) ((v.near Q).cl i α) ((v.far Q).cl i ((high i).cl (row lam (1, s.Δ) j i))) ∧
      Agree ((v.near s.Q').change i) ((v.far s.Q').cl i ((high i).cl (row lam (1, s.Δ) j i))) ((v.far s.Q').cl i ((high i).cl (row lam (1, 0) j i))) := by
    obtain rfl | ne := eq_or_ne i j
    · refine ⟨_, (allowed_self s.nef.2.1 1).cl (v.changeN Q), ?_⟩
      simp only [v.far_high, v.near_cl, row, lt_irrefl, ite_true, ite_false]
      exact ⟨v.agree_far s.far, v.agree_near s.near, v.agree_near s.blindClassesAgree⟩
    obtain ⟨g, h⟩ := h Q i lt ne
    refine ⟨_, ((allowed_self s.nef.1 1).row l i).cl g.change, .of_eq ?_, .of_eq ?_, .of_eq ?_⟩ <;> simp only [h, row, ne, ite_false]
  choose α a a₃ a₂ a₁ using fun i : Fin n => this i i.2
  refine T.lowers 𝓛 (near := v.near Q) (near' := v.near s.Q') (g' := v.toN s.Q') (Multi.Hom.ext (v.near_comm Q)) (Multi.Hom.ext (v.near_comm s.Q')) (fun R r i => ?_)
    (c (nef_rulings _ fun _ => by simp)) (c s.nef.1) (T.mem_curves (v.toN Q) m a) (c s.nef.2.2) a₃ a₂ a₁
  obtain ⟨δ, h⟩ := exists_blinding s.flags r i
  exact ⟨⟨(δ.upow v.𝒰).toPSpec, ⟨(δ.upow _).on, fun x => (δ.upow _).base (v.σ₀.on x)⟩, r⟩, fun _ _ _ _ y z => h.upow v.𝒰 y (v.σ.on z)⟩

theorem at_le [Fintype J] {L : Ideals _ T.u n J} {X : Sheaf n _ J} {W R} (r : ∀ j, L.sys j ∈ Set.range T.labels.sys) (x : X.Fits L (base.upow T.𝒰) W R)
    (m : j ∈ Set.Ioo 0 n) (near : ‖lam - (1, D)‖ ≤ ε) : letI Y := X.twisted L (base.upow T.𝒰); (1 - 16 * ε) * (T.at j (1, D) Y - T.height) ≤ T.at j lam Y - T.height := by
  have pos : T.height ≤ T.at j _ _ := T.height_le r x (T.mem_curves base m fun i => ((allowed_self s.nef.2.2 (3 / 4)).row l i).cl (high i).change) fun i z => by simp [row, z, m.1]
  generalize X.twisted L (base.upow T.𝒰) = Y at *
  let f := ((A.diag T.𝒰).ground j).comp (high j)
  have eq α β : T.at j α Y - T.at j β Y = T.w ⟨j, m.2⟩ * dot (f.cl (α - β)) ((A.upow T.𝒰).fibre T.u Y ⟨j, m.2⟩) := by
    simp only [T.curve_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_single ⟨j, m.2⟩ fun i ne => by simp only [row, Fin.val_ne_of_ne ne, ite_false, sub_self]]
    simp only [row, lt_irrefl, ite_true, ite_false, map_sub, dot_sub_left, mul_sub]
    rw [Ground.Hom.cl_comp, Ground.Hom.cl_comp]; simp [dot]
  have q := nef_fibre (A := _) T.pos Y ⟨j, m.2⟩
  generalize (A.upow T.𝒰).fibre T.u Y ⟨j, m.2⟩ = ξ at *
  have a := (abs_le.1 ((abs_dot_le (f.cl (lam - (1, D))) ξ).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_eq_of_le (by simp [Prod.norm_def, -map_sub]) near) q.norm_le
    (norm_nonneg _) ((norm_nonneg _).trans near)) zero_le_four))).1
  have b := eq (1, D) ((fun _ => 3 / 4), D)
  simp only [Prod.mk_sub_mk, sub_self, dot, IsChange.cl_fst, IsChange.cl_snd, map_zero, inner_zero_left, Pi.sub_apply, Pi.one_apply] at b
  linear_combination mul_le_mul_of_nonneg_left a (T.nonneg ⟨j, m.2⟩) - eq lam (1, D) - 16 * ε * b + 16 * mul_le_mul_of_nonneg_left pos ((norm_nonneg _).trans near)

theorem narrows (h : ∀ j < n, Isolated n base e high j) (one : 1 ≤ θ) (near : ‖lam - (1, D)‖ ≤ (1 - θ⁻¹) / 16) (two : 1 < n) : T.Narrows (θ ^ (n - 1)) := by
  have pos := one_pos.trans_le one
  have step j (m : j ∈ Set.Ioo 0 n) := ((T.lowers_at s l m (h j m.2) (.range T.labels.sys)).comp fun _ _ l => sub_le_sub_right l T.height).mono
    (κ := fun X => θ * (T.at (j + 1) (1, 0) X - T.height)) fun r x => by
      have e : row lam (1, 0) (j + 1) = row lam lam j := funext fun i => by grind [row]
      have := T.at_le s l r x m near
      rwa [mul_div_cancel₀ _ (by simp), sub_sub_cancel, inv_mul_le_iff₀ pos, «at», «at», ← e] at this
  have all j (p : 1 ≤ j) : j < n → Lowers T.u (.range T.labels.sys) (base.upow T.𝒰) (base.upow T.𝒰) (fun X => θ ^ j * (T.at (j + 1) (1, 0) X - T.height))
      fun X => T.at 1 (1, 0) X - T.height := by
    induction j, p using Nat.le_induction with
    | base => exact fun l => by simpa only [pow_one] using step 1 ⟨one_pos, l⟩
    | succ j _ k => exact fun l => by simpa only [pow_succ, mul_assoc] using ((step _ ⟨j.succ_pos, l⟩).comp (monotone_mul_left_of_nonneg (pow_pos pos j).le)).trans T.top (k (by omega))
  have a (i : Fin n) : row lam (1, 0) n i = lam := by simp [row]
  have b i : (high i).cl (row lam (1, 0) 1 i) = if i = 0 then (high i).cl lam else (1, 0) := by split_ifs <;> simp [row, *, Prod.ext_iff]
  exact T.narrows_of_lowers (by simpa only [Nat.sub_add_cancel two.le, «at», a, b] using all (n - 1) (by omega) (by omega))

end Tower
end RankTwoForms.Hybrid
