import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms

noncomputable section
namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf

variable {K L : Ground} {u : ℕ → ℕ} {X Y : ℕ → Sys (Fun K.k)}

scoped notation "𝒩" => (Ultrafilter.toFilter (hyperfilter ℕ))

abbrev fam (K : Ground) (u : ℕ → ℕ) := K.S.V.family.scale u

def up (f : K.Hom L) : (ℕ → Sys (Fun K.k)) →* ℕ → Sys (Fun L.k) := (Fun.map f.emb).sysMap.compLeft ℕ

theorem up_apply (f : K.Hom L) (n) : up f X n = (Fun.map f.emb).sysMap (X n) := rfl

theorem exists_changes (f : K.Hom L) (u) : ∃ e : Changes (fam K u) (fam L u), e.sys = up f := by
  obtain ⟨e, h⟩ := f.change
  refine ⟨e.family.scale u, funext₂ fun X n => ?_⟩
  change (X n).map e.toPartialFieldEmb.toPPoint = _
  rw [h]; rfl

theorem over_up (f : K.Hom L) (x : (fam K u).Over X) : (fam L u).Over (up f X) := let ⟨e, h⟩ := exists_changes f u; h ▸ e.over x

theorem rational_up (f : K.Hom L) (x : (fam K u).Rational X) : (fam L u).Rational (up f X) := let ⟨e, h⟩ := exists_changes f u; h ▸ e.rational x

theorem deg_up (f : K.Hom L) (x : (fam K u).Over X) : (fam L u).deg (up f X) = (fam K u).deg X := let ⟨e, h⟩ := exists_changes f u; h ▸ e.deg x

export Balls (fixed_map cls_map)

theorem const_map (f : K.Hom L) {C : (Fun K.k).Sub Unit} (c : K.S.V.const C) : L.S.V.const (Fun.map f.emb C) := by
  obtain ⟨e, h⟩ := f.change
  have := e.const c
  rwa [h] at this

theorem incl_up (f : K.Hom L) (h : (fam K u).Incl X Y) : (fam L u).Incl (up f X) (up f Y) := fun ε e => (h ε e).mono fun n ⟨Q, N, A, N', A', q, z, a, b, l, d, s⟩ => by
  let σ := Fun.map f.emb
  refine ⟨σ Q, σ N, σ A, σ N', σ A', const_map f q, fun e => z (by simpa using congr(rk $e)), by simpa [up_apply] using congr(σ.sysMap $a), by simpa [up_apply] using congr(σ.sysMap $b), by simpa, ?_, ?_⟩
  · simpa [up_apply, ← Hom.map_inf] using d
  · simpa [up_apply, ← Hom.map_sup] using s

theorem converges_up (f : K.Hom L) (x : (fam K u).Converges X) : (fam L u).Converges (up f X) := by
  refine ⟨rational_up f x.rational, x.term.mono fun _ => fixed_map f, fun i => ?_⟩
  rw [deg_up f x.rational.over]
  refine (x.tendsto i).congr' (x.term.mono fun n (x : K.S.Fixed _) => congrArg (· / _) ?_)
  exact (x.cls_fst i).symm.trans (congr($(cls_map f x).1 i).symm.trans ((fixed_map f x).cls_fst i))

def old (u : ℕ → ℕ) (X : ℕ → Sys (Fun K.k)) (n : ℕ) : K.S.SystemClass₂ := (u n : ℝ)⁻¹ • K.S.cls (X n)

theorem nef_term_class (n) : Nef (old u X n) := (nef_cls _).smul (by positivity)

inductive HasTerms : (fam K u).Cl → (ℕ → K.S.SystemClass₂) → Prop
  | cls {X : _} : (fam K u).Converges X → HasTerms ((fam K u).cls X) (old u X)
  | rulings : HasTerms (fam K u).rulings fun _ => (1, 0)
  | add {ξ η : _} {f g : _} : HasTerms ξ f → HasTerms η g → HasTerms (ξ + η) fun n => f n + g n
  | smul {ξ : _} {f : _} (t : ℝ) : HasTerms ξ f → HasTerms (t • ξ) fun n => t • f n
  | near {ξ : _} {f g : _} : HasTerms ξ f → Tendsto (fun n => g n - f n) 𝒩 (𝓝 0) → HasTerms ξ g

variable (top : Tendsto u 𝒩 atTop)

include top in
theorem unit_eq (K) : ∀ᶠ n in 𝒩, (fam K u).unit n = u n := (top.eventually_ge_atTop 1).mono fun n h => by simpa

namespace HasTerms
variable {ξ η : (fam K u).Cl} {f g : ℕ → K.S.SystemClass₂} {α β : K.S.SystemClass₂}

theorem congr (x : HasTerms ξ f) (e : ∀ᶠ n in 𝒩, g n = f n) : HasTerms ξ g := x.near (tendsto_const_nhds.congr' (e.mono fun _ e => by simp [e]))

theorem limit (x : HasTerms ξ f) (e : Tendsto f 𝒩 (𝓝 α)) : HasTerms ξ fun _ => α := x.near (by simpa using e.const_sub α)

theorem sub (x : HasTerms ξ f) (y : HasTerms η g) : HasTerms (ξ - η) fun n => f n - g n := by simpa [sub_eq_add_neg] using x.add (y.smul (-1))

theorem up (f : K.Hom L) (x : (fam K u).Converges X) : HasTerms ((fam L u).cls (up f X)) fun n => f.cl (old u X n) :=
  (cls (converges_up f x)).congr (x.term.mono fun n x => by simp only [old, up_apply, cls_map f x, map_smul])

include top

theorem fst (x : HasTerms ξ f) (i) : Tendsto (fun n => (f n).1 i) 𝒩 (𝓝 ((fam K u).degree i ξ)) := by
  induction x with
  | cls x =>
    rw [Varieties.degree_cls x.rational]
    refine (x.tendsto i).congr' ?_
    filter_upwards [x.term, unit_eq top K] with n (x : K.S.Fixed _) e
    rw [e, div_eq_inv_mul]
    exact congrArg _ (x.cls_fst i).symm
  | rulings => simp
  | add _ _ a b => simpa using a.add b
  | smul t _ a => simpa using a.const_mul t
  | near _ e a => simpa using (e.fst_nhds.apply_nhds i).add a

theorem degree (x : HasTerms ξ f) : Tendsto (fun n => dot (1, 0) (f n)) 𝒩 (𝓝 ((fam K u).dot (fam K u).rulings ξ)) := by
  simpa [Varieties.dot_rulings, add_comm] using (x.fst top 0).add (x.fst top 1)

theorem bounded (x : HasTerms ξ f) : ∃ C, ∀ᶠ n in 𝒩, ‖f n‖ ≤ C := by
  induction x with
  | cls x => exact ⟨_, ((((cls x).fst top 0).add ((cls x).fst top 1)).eventually_le_const (lt_add_one _)).mono fun n => (nef_term_class n).norm_le.trans⟩
  | rulings => exact ⟨_, .of_forall fun _ => le_rfl⟩
  | add _ _ a b => exact ⟨_, (a.choose_spec.and b.choose_spec).mono fun n h => norm_add_le_of_le h.1 h.2⟩
  | smul t _ a => exact ⟨‖t‖ * a.choose, a.choose_spec.mono fun n h => by rw [norm_smul]; gcongr⟩
  | near _ e a => exact ⟨_, (a.choose_spec.and (e.norm.eventually_le_const (lt_add_one _))).mono fun n h => (norm_le_insert' ..).trans (add_le_add h.1 h.2)⟩

theorem dot_null (x : HasTerms ξ f) (e : Tendsto g 𝒩 (𝓝 0)) : Tendsto (fun n => dot (f n) (g n)) 𝒩 (𝓝 0) :=
  let ⟨C, h⟩ := x.bounded top
  squeeze_zero_norm' (a := fun n => 4 * (C * ‖g n‖)) (h.mono fun n h => (abs_dot_le ..).trans (by gcongr)) (by simpa using (e.norm.const_mul C).const_mul 4)

protected theorem dot (x : HasTerms ξ f) (y : HasTerms η g) : Tendsto (fun n => dot (f n) (g n)) 𝒩 (𝓝 ((fam K u).dot ξ η)) := by
  have key {ξ η : (fam K u).Cl} {f g} (x : HasTerms ξ f) (y : HasTerms η g)
      (h : ∀ X, (fam K u).Converges X → Tendsto (fun n => dot (old u X n) (f n)) 𝒩 (𝓝 ((fam K u).dot ((fam K u).cls X) ξ))) :
      Tendsto (fun n => dot (f n) (g n)) 𝒩 (𝓝 ((fam K u).dot ξ η)) := by
    induction y with
    | cls y => simpa only [dot_comm (f _), Varieties.dot_comm ξ] using h _ y
    | rulings => simpa only [dot_comm (f _), Varieties.dot_comm ξ] using x.degree top
    | add _ _ a b => simpa using a.add b
    | smul t _ a => simpa using a.const_mul t
    | near _ e a => simpa using (x.dot_null top e).add a
  refine key x y fun Y y => key (cls y) x fun X x => (x.tendsto_dot y).congr' ((unit_eq top K).mono fun n e => ?_)
  simp only [old, dot_smul_left, dot_smul_right, dot_cls, e, Varieties.dot_apply, ← mul_assoc, ← sq, inv_pow]
  exact div_eq_inv_mul ..

theorem dot_eq (x : HasTerms ξ fun _ => α) (y : HasTerms η fun _ => β) : (fam K u).dot ξ η = dot α β := tendsto_nhds_unique (x.dot top y) tendsto_const_nhds

theorem pow {X} {k : ℕ → ℕ} {t : ℝ} (x : K.S.Fixed X) (h : Tendsto (fun n => (k n / u n : ℝ)) 𝒩 (𝓝 t)) :
    HasTerms ((fam K u).cls fun n => X ^ k n) fun _ => t • K.S.cls X :=
  (cls (x.converges_pow top h).2).limit ((h.smul_const _).congr fun n => by simp [old, cls_pow x, smul_smul, div_eq_inv_mul])

end HasTerms

theorem exists_converges (x : (fam K u).Rational X) : ∃ Y, (fam K u).Converges Y ∧ (fam K u).Incl X Y ∧ (fam K u).Incl Y X := by
  choose N A e using fun n => (X n).exists_rep
  obtain rfl := funext e
  obtain ⟨B, l, t, c⟩ := x.exists_converges
  exact ⟨_, c, (Varieties.Limit.tendsto_share x.over (.of_forall l) t).2⟩

theorem exists_terms (x : (fam K u).Rational X) : ∃ Y, HasTerms ((fam K u).cls X) (old u Y) := by
  obtain ⟨Y, y, a, b⟩ := exists_converges x
  exact ⟨Y, (a.cls_le x.over y.rational).antisymm (b.cls_le y.rational.over x) ▸ .cls y⟩

end RankTwoForms.Nagata
