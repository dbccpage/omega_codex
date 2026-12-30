import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.RankTwo.GenericSurface.Defs

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {ι : Type} [Finite ι] {X : Ω.Sub ι} {Z Z' : Sys Ω} {k F : SubField Ω} {Λ ε d d' : ℝ}

namespace GaussianFoundations.Galois.SitedFieldEmbedding
variable (σ : SitedFieldEmbedding Ω Ω') {k' : SubField Ω'}

def sysMap : Sys Ω →* Sys Ω' where
  toFun := Sys.map (σ.toPartialFieldEmb ⊤).toPPoint
  map_one' := Sys.map_one _
  map_mul' X Y := by
    obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
    simp [sys_mul n a n' a', Sys.map_sys, sys_mul (σ.on n) (σ.on a) (σ.on n') (σ.on a')]

@[simp] theorem sysMap_sys (N A : Ω.Sub Unit) : σ.sysMap (sys N A) = sys (σ N) (σ A) := Sys.map_sys _ trivial trivial
@[simp] theorem rank_sysMap : (σ.sysMap Z).rank = Z.rank := by obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp
@[simp] theorem size_sysMap : (σ.sysMap Z).size = Z.size := by obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp

theorem over_sysMap (h : ∀ K : Ω.Sub Unit, k' (σ K) ↔ k K) : (σ.sysMap Z).Over k' ⊤ ↔ Z.Over k ⊤ := by
  obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp [h]

theorem hull_sysMap (onto : ∀ K' : Ω'.Sub Unit, k' K' ↔ ∃ K, k K ∧ σ K = K') : (σ.sysMap Z).hull k' Λ = Z.hull k Λ := by
  obtain ⟨N, A, rfl⟩ := Z.exists_rep
  simp [Sys.hull_sys, ← unnormalisedHull_emb (σ.toPartialFieldEmb ⊤) le_top onto (N := N) (A := A) trivial trivial]

end GaussianFoundations.Galois.SitedFieldEmbedding

namespace Maass.Height
variable {h : Height k F}

def Exactly (h : Height k F) (Z : Sys Ω) (d : ℝ) : Prop := ∃ A, sys ⊤ A = Z ∧ F A ∧ Bdl (h.emb A) ∧ ht (h.emb A) = d * (1 - rk A)

theorem exactly_sys {N A : Ω.Sub Unit} : h.Exactly (sys N A) d ↔ N = ⊤ ∧ F A ∧ Bdl (h.emb A) ∧ ht (h.emb A) = d * (1 - rk A) := by
  refine ⟨fun ⟨B, e, f, b, t⟩ => ?_, fun ⟨e, t⟩ => ⟨A, e ▸ rfl, t⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  simp [h.emb.map_perm g f, Invariant.ht_perm g b, f, b, t]

theorem Exactly.one : h.Exactly 1 0 := ⟨⊥, rfl, by simp⟩

theorem Exactly.mul (x : h.Exactly Z d) (y : h.Exactly Z' d') : h.Exactly (Z * Z') (d + d') := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair Z Z'
  obtain ⟨rfl, f, b, t⟩ := exactly_sys.1 x
  obtain ⟨rfl, f', b', t'⟩ := exactly_sys.1 y
  have i := On.indep_compl a a'
  rw [sys_mul n a n' a', exactly_sys, h.emb.map_sup f f', (h.indep f f' i).ht_sup b b', i.rk_sup, t, t', h.emb.rk_eq f, h.emb.rk_eq f']
  exact ⟨by simp, Class.sup _ f f', Class.sup _ b b', by ring⟩

theorem Exactly.tilt_le (x : h.Exactly Z d) (p : 0 < Z.rank) (l : 0 ≤ Λ) : h.tilt Z Λ ≤ d := by
  obtain ⟨A, rfl, f, b, t⟩ := x
  rw [h.tilt_sys (Class.top _) f, div_le_iff₀ (by simpa using p)]
  simpa [exc, t] using tiltHt_le_ht l b

end Maass.Height

namespace RankTwoForms
open Lattices
variable {m u : Member} {s s' : Multiset Member} {g : G} {i : Fin 2} {n : ℕ}

namespace Member

def degree (s : Multiset Member) (i : Fin 2) : ℝ := (s.map (·.scale i)).sum

@[simp] theorem degree_zero : degree 0 i = 0 := rfl
@[simp] theorem degree_cons : degree (m ::ₘ s) i = m.scale i + degree s i := by simp [degree]
@[simp] theorem degree_singleton : degree {m} i = m.scale i := by simp [degree]
@[simp] theorem degree_add : degree (s + s') i = degree s i + degree s' i := by simp [degree]
@[simp] theorem degree_replicate : degree (.replicate n m) i = n * m.scale i := by simp [degree]
@[simp] theorem degree_nsmul : degree (n • s) i = n * degree s i := by simp [degree, Multiset.map_nsmul, Multiset.sum_nsmul]
@[simp] theorem degree_mul : degree (s.map (· * u)) i = degree s i * u.scale i := by simp [degree, Multiset.sum_map_mul_right]
@[simp] theorem degree_mirror : degree (s.map mirror) i = degree s i.rev := by simp [degree, Function.comp_def]

theorem degree_nonneg (s i) : 0 ≤ degree s i := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons m s h => simpa using add_nonneg (m.pos i).le h

theorem le_degree (h : m ∈ s) (i) : m.scale i ≤ degree s i := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  simp [degree_nonneg]

end Member

namespace Members
variable (S : Members Ω)

theorem rich : S.const.Rich := ⟨S.packings, S.swaps.mono le_rfl le_top⟩

@[simp] theorem const_act_iff : S.const (S.act m X) ↔ S.const X := ⟨fun h => by simpa using S.const_act m⁻¹ h, S.const_act m⟩
@[simp] theorem const_mirror_iff : S.const (S.mirror X) ↔ S.const X := ⟨fun h => S.mirror_mirror X ▸ S.const_mirror h, S.const_mirror⟩

theorem onto_act (m) (X : Ω.Sub ι) : S.const X ↔ ∃ K, S.const K ∧ S.act m K = X :=
  ⟨fun h => ⟨S.act m⁻¹ X, by simpa⟩, fun ⟨_, h, e⟩ => e ▸ S.const_act m h⟩

theorem onto_mirror (X : Ω.Sub ι) : S.const X ↔ ∃ K, S.const K ∧ S.mirror K = X :=
  ⟨fun h => ⟨_, S.const_mirror h, S.mirror_mirror X⟩, fun ⟨_, h, e⟩ => e ▸ S.const_mirror h⟩

@[simp] theorem member_one : S.member 1 = S.coord := S.act.one_apply _
theorem act_coord : S.act m S.coord = S.member m := rfl
@[simp] theorem act_member : S.act u (S.member m) = S.member (m * u) := (S.act.mul_apply ..).symm
@[simp] theorem mirror_member : S.mirror (S.member m) = S.member m.mirror := by simp only [member, S.mirror_act, S.mirror_coord]
@[simp] theorem rk_member : rk (S.member m) = 1 / 2 := by simp [member, S.rk_coord]
theorem on_member (m) : On S.sites (S.member m) := (S.act m).on S.on_coord
@[fun_prop] theorem continuous_member : Continuous S.member := S.act.continuous _
@[simp] theorem dist_member_mul (v) : dist (S.member (m * v)) (S.member (u * v)) = dist (S.member m) (S.member u) := by simp [← act_member]

@[simp] theorem value_one {e} : S.value g 1 e = S.fixed g e := by simp [value, Leg.cls]
@[simp] theorem rk_value {e} : rk (S.value g m e) = 1 / 2 := by simp [value, S.rk_fixed _ _]
@[simp] theorem const_value {e} (g m) : S.const (S.value g m e) := S.const_act m (S.const_fixed _ _)
theorem on_value {e} (g m) : On S.sites (S.value g m e) := (S.act m).on (S.on_fixed _ _)

theorem value_mul {e} : S.value g (m * u) e = S.act u (S.value (u.g * g * dil (u.leg 0 / u.leg 1)) m (e + (u.leg 0 / u.leg 1).cls)) := by
  have : (m * u).leg 0 / (m * u).leg 1 = u.leg 0 / u.leg 1 * (m.leg 0 / m.leg 1) := by simp [div_mul_div_comm, mul_comm]
  simp only [value, this, S.act.mul_apply, Member.mul_g, dil_mul, mul_assoc, add_assoc]; rfl

theorem act_value {e} : S.act u (S.value g m e) = S.value (u.g⁻¹ * g * (dil (u.leg 0 / u.leg 1))⁻¹) (m * u) (e - (u.leg 0 / u.leg 1).cls) := by
  rw [value_mul, sub_add_cancel]; simp [mul_assoc]

theorem value_translate (h) {e} : S.value g (m * .translate h) e = S.value (h * g) m e := by simp [value_mul, S.act_translate, Leg.cls]

@[simp] theorem mirror_valueOn {e} : S.mirror (S.value g m e) = S.value (g * fricke) m.mirror (-e) := by
  simp [value, S.mirror_act, S.mirror_fixedOn, mul_assoc, dil_mul_fricke, ← dil_inv, add_comm, Leg.cls]

theorem mirror_value : S.mirror (S.value g m) = S.value (g * fricke) m.mirror := S.mirror_valueOn

theorem formula_const (h : S.const X) : S.Formula X := Class.le_adjoin _ _ h

theorem formula_le {P : Class Ω} (c : S.const.toClass ≤ P) (h : ∀ g m, P (perm g (S.member m))) : S.Formula ≤ P :=
  Class.adjoin_le.2 ⟨c, fun p => h p.1 p.2⟩

theorem formula_copy (g m) : S.Formula (perm g (S.member m)) := Class.adjoin_self _ (allCopies S.member) (g, m)
@[simp] theorem formula_member (m) : S.Formula (S.member m) := by simpa using S.formula_copy 1 m
@[simp] theorem formula_coord : S.Formula S.coord := S.member_one ▸ S.formula_member 1

theorem formula_perm (g) (h : S.Formula X) : S.Formula (perm g X) :=
  S.formula_le (P := S.Formula.preimage (perm g).toHom) (fun _ _ _ c => S.formula_const (S.const.perm_mem g c))
    (fun _ _ => by simp [← perm_mul, formula_copy]) h

theorem formula_act (m) (h : S.Formula X) : S.Formula (S.act m X) :=
  S.formula_le (P := S.Formula.preimage (S.act m).toHom) (fun _ _ _ c => S.formula_const (S.const_act m c)) (by simp [formula_copy]) h

theorem formula_mirror (h : S.Formula X) : S.Formula (S.mirror X) :=
  S.formula_le (P := S.Formula.preimage S.mirror.toHom) (fun _ _ _ c => S.formula_const (S.const_mirror c)) (by simp [formula_copy]) h

@[simp] theorem rawHull_act (N A : Ω.Sub ι) : rawHull S.const Λ (S.act m N) (S.act m A) = rawHull S.const Λ N A :=
  unnormalisedHull_emb ((S.act m).toPartialFieldEmb ⊤) le_top (S.onto_act m) trivial trivial Λ

@[simp] theorem rawHull_mirror (N A : Ω.Sub ι) : rawHull S.const Λ (S.mirror N) (S.mirror A) = rawHull S.const Λ N A :=
  unnormalisedHull_emb (S.mirror.toPartialFieldEmb ⊤) le_top S.onto_mirror trivial trivial Λ

@[simp] theorem hull_act : ((S.act m).sysMap Z).hull S.const Λ = Z.hull S.const Λ := SitedFieldEmbedding.hull_sysMap _ (S.onto_act m)
@[simp] theorem hull_mirror : (S.mirror.sysMap Z).hull S.const Λ = Z.hull S.const Λ := SitedFieldEmbedding.hull_sysMap _ S.onto_mirror
@[simp] theorem over_act : ((S.act m).sysMap Z).Over S.const ⊤ ↔ Z.Over S.const ⊤ := SitedFieldEmbedding.over_sysMap _ (by simp)
@[simp] theorem over_mirror : (S.mirror.sysMap Z).Over S.const ⊤ ↔ Z.Over S.const ⊤ := SitedFieldEmbedding.over_sysMap _ (by simp)

@[simp] theorem act_one_sys : (S.act 1).sysMap Z = Z := by obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp

@[simp] theorem act_act_sys : (S.act u).sysMap ((S.act m).sysMap Z) = (S.act (m * u)).sysMap Z := by
  obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp [S.act.mul_apply]

@[simp] theorem mirror_mirror_sys : S.mirror.sysMap (S.mirror.sysMap Z) = Z := by obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp [S.mirror_mirror]

theorem mirror_act_sys : S.mirror.sysMap ((S.act m).sysMap Z) = (S.act m.mirror).sysMap (S.mirror.sysMap Z) := by
  obtain ⟨N, A, rfl⟩ := Z.exists_rep; simp [S.mirror_act]

@[simp] theorem act_sys : (S.act u).sysMap (S.sys m) = S.sys (m * u) := by simp [sys]
@[simp] theorem mirror_sys : S.mirror.sysMap (S.sys m) = S.sys m.mirror := by simp [sys]
@[simp] theorem rank_sys : (S.sys m).rank = 1 / 2 := by norm_num [sys, exc]
@[simp] theorem size_sys : (S.sys m).size = 1 := by simp [sys]
@[simp] theorem over_sys (m) : (S.sys m).Over S.const ⊤ := by norm_num [sys, exc]

@[simp] theorem prod_zero : S.prod 0 = 1 := rfl
@[simp] theorem prod_cons : S.prod (m ::ₘ s) = S.sys m * S.prod s := by simp [prod]
@[simp] theorem prod_singleton : S.prod {m} = S.sys m := by simp [prod]
@[simp] theorem prod_add : S.prod (s + s') = S.prod s * S.prod s' := by simp [prod]
@[simp] theorem prod_replicate : S.prod (.replicate n m) = S.sys m ^ n := by simp [prod]
@[simp] theorem prod_nsmul : S.prod (n • s) = S.prod s ^ n := by simp [prod, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem prod_sum {α : Type*} (t : Finset α) (s : α → Multiset Member) : S.prod (∑ a ∈ t, s a) = ∏ a ∈ t, S.prod (s a) := by
  induction t using Finset.cons_induction <;> simp [*]

@[simp] theorem act_prod : (S.act u).sysMap (S.prod s) = S.prod (s.map (· * u)) := by induction s using Multiset.induction <;> simp [*]
@[simp] theorem mirror_prod : S.mirror.sysMap (S.prod s) = S.prod (s.map Member.mirror) := by induction s using Multiset.induction <;> simp [*]
theorem rank_prod : (S.prod s).rank = (1 / 2) ^ s.card := by induction s using Multiset.induction <;> simp [*, pow_succ']
@[simp] theorem size_prod : (S.prod s).size = 1 := by induction s using Multiset.induction <;> simp [*]
@[simp] theorem over_prod (s) : (S.prod s).Over S.const ⊤ := by induction s using Multiset.induction <;> simp [*, Sys.Over.mul]

end Members

namespace Presurface
variable (S : Presurface Ω)

theorem exists_formula (X : Ω.Sub ι) (e : 0 < ε) : ∃ Y, S.Formula Y ∧ dist X Y < ε :=
  Class.closure_iff.1 (SubField.adjoin_iff_span.1 (S.generate ▸ trivial)) ε e

theorem dist_member : ∃ C ≥ 0, ∀ m u, dist (S.member m) (S.member u) ^ 2 ≤ C * (m * u⁻¹).move := by
  obtain ⟨C, h⟩ := S.holder
  refine ⟨|C|, abs_nonneg _, fun m u => ?_⟩
  rw [← S.dist_member_mul u⁻¹, mul_inv_cancel, S.member_one]
  exact (h _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Member.move_nonneg _))

theorem height_apply : (S.height i).emb X = S.line.emb (S.side i X) := rfl
theorem height_zero : (S.height 0).emb X = S.line.emb X := rfl
theorem height_one : (S.height 1).emb X = S.line.emb (S.mirror X) := rfl

theorem bdl_height_emb_of_formula (h : S.Formula X) (i) : Bdl ((S.height i).emb X) := by fin_cases i; exacts [S.bdl h, S.bdl (S.formula_mirror h)]

theorem height_act (h : S.Formula X) (i m) : ht ((S.height i).emb (S.act m X)) = m.scale i * ht ((S.height i).emb X) := by
  fin_cases i
  · exact S.ht_act m h
  · exact (congrArg (ht <| S.line.emb ·) (S.mirror_act m X)).trans (S.ht_act m.mirror (S.formula_mirror h))

theorem height_mirror (X : Ω.Sub ι) (i) : ht ((S.height i).emb (S.mirror X)) = ht ((S.height i.rev).emb X) := by
  fin_cases i
  exacts [rfl, congrArg (ht <| S.line.emb ·) (S.mirror_mirror X)]

theorem le_tilt_act (h : S.Formula X) (i) (e : 0 < ε) : ∀ᶠ Λ in atTop, ∀ m : Member,
    m.scale i * (ht ((S.height i).emb X) - ε) ≤ tiltHt (Λ * m.scale i) ((S.height i).emb (S.act m X)) := by
  obtain ⟨Λ, l, t⟩ : ∃ Λ > 0, ∀ m : Member, m.scale i * (ht ((S.height i).emb X) - ε) ≤ tiltHt (Λ * m.scale i) ((S.height i).emb (S.act m X)) := by
    fin_cases i
    · exact S.le_tilt h ε e
    · refine (S.le_tilt (S.formula_mirror h) ε e).imp fun Λ t => ⟨t.1, fun m => ?_⟩
      have := t.2 m.mirror
      rwa [← S.mirror_act] at this
  filter_upwards [eventually_ge_atTop Λ] with Λ' le m
  have := m.pos i
  exact (t m).trans (tiltHt_mono (by positivity) (by gcongr) _)

@[simp] theorem height_coord : ht ((S.height i).emb S.coord) = 1 / 2 := by
  fin_cases i
  exacts [S.ht_coord, (congrArg (ht <| S.line.emb ·) S.mirror_coord).trans S.ht_coord]

@[simp] theorem height_member : ht ((S.height i).emb (S.member m)) = m.scale i / 2 := by
  rw [Members.member, S.height_act S.formula_coord, height_coord]; ring

def degree (X : Ω.Sub Unit) (i : Fin 2) : ℝ := ht ((S.height i).emb X) / (1 - rk X)

variable {X : Ω.Sub Unit}

@[simp] theorem degree_coord : S.degree S.coord i = 1 := by norm_num [degree, S.rk_coord]
@[simp] theorem degree_member : S.degree (S.member m) i = m.scale i := by simp [degree]; ring
theorem degree_act (h : S.Formula X) : S.degree (S.act m X) i = m.scale i * S.degree X i := by simp [degree, S.height_act h, mul_div_assoc]
theorem degree_nonneg (h : S.Formula X) (i) : 0 ≤ S.degree X i := div_nonneg (Degrees.ht_nonneg (S.bdl_height_emb_of_formula h i)) (sub_nonneg.2 (rk_le_one _))

theorem exactly_formula (h : S.Formula X) (r : rk X < 1) (i) : (S.height i).Exactly (sys ⊤ X) (S.degree X i) :=
  ⟨X, rfl, trivial, S.bdl_height_emb_of_formula h i, (div_mul_cancel₀ _ (sub_pos.2 r).ne').symm⟩

theorem exactly_prod (s i) : (S.height i).Exactly (S.prod s) (Member.degree s i) := by
  induction s using Multiset.induction with
  | empty => exact .one
  | cons m s h => simpa [Members.sys] using (S.exactly_formula (S.formula_member m) (by norm_num) i).mul h

theorem tilt_prod (s i) (l : 0 ≤ Λ) : (S.height i).tilt (S.prod s) Λ ≤ Member.degree s i := (S.exactly_prod s i).tilt_le (S.over_prod s).pos l

end Presurface
end RankTwoForms
