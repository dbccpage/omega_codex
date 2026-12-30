import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Layer
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.Completion

noncomputable section
namespace Maass.Remote.Depth
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Sheaf Lin.Sub Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {v : L.Place} {a b ε : ℝ} {S : Set Site}

theorem abs_integral_sub_le (F : L.Sheaf ι) (G : L.Sheaf κ) (p : 0 < b) (l : b ≤ a) {c : ℝ} (e : b * c = lenTo F v b) :
    |(∫ s in Ioc 0 a, (Nat.card ι - tail F v s) * (Nat.card κ - tail G v s)) - c * lenTo G v a| ≤ Nat.card κ * (lenTo F v a - a * c + Nat.card ι * b) := by
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_right (e ▸ lenTo_nonneg ..) p
  have c1 : c ≤ Nat.card ι - tail F v b := le_of_mul_le_mul_left (e.trans_le (lenTo_le F v p.le)) p
  have g (s) : |Nat.card κ - tail G v s| ≤ Nat.card κ := by rw [abs_of_nonneg] <;> simp
  have i (d s t : ℝ) : IntegrableOn (fun s => (d - tail F v s) * (Nat.card κ - tail G v s)) (Ioc s t) :=
    (integrableOn_sub_tail F ..).mul_bdd (integrableOn_sub_tail G ..).1 (.of_forall g)
  rw [lenTo, ← integral_const_mul, ← integral_sub (i ..) ((integrableOn_sub_tail G ..).const_mul _)]
  simp only [← sub_mul, sub_right_comm _ _ c]
  rw [← Ioc_union_Ioc_eq_Ioc p.le l, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (i ..) (i ..), add_comm, mul_add]
  refine norm_add_le_of_le (E := ℝ) ?_ ?_
  · refine (norm_integral_le_of_norm_le ((integrableOn_sub_tail F (Nat.card ι - c) v b a).mul_const (Nat.card κ))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s m => ?_)).trans_eq ?_
    · have : 0 ≤ Nat.card ι - c - tail F v s := by linarith [antitone_tail F v m.1.le]
      exact norm_mul_le_of_le (abs_of_nonneg this).le (g s)
    · simp only [integral_mul_const, sub_right_comm _ c]
      rw [integral_sub (integrableOn_sub_tail ..) (by simp), ← lenTo_sub F v p.le l, ← e]; simp [l]; ring
  · refine (norm_setIntegral_le_of_norm_le_const (C := Nat.card ι * Nat.card κ) (by simp) fun s _ => norm_mul_le_of_le (abs_le.2 ?_) (g s)).trans_eq
      (by simp [p.le]; ring)
    constructor <;> linarith [tail_nonneg F v s, tail_nonneg F v b, tail_le_card F v s]

variable [Locals L] (r : RegularPlace v) (p : 0 < a)
include r p

theorem rk_map_mem (f : Mat ι κ) (X : L.Sub ι) (e : ε ∈ Ioo 0 1) : rk ((redAt v a X).map f) ∈ Icc ((1 - ε) * rkAt v (ε * a) f X) (rkAt v a f X) := by
  induction X using Dense.induction (Degrees.dense (L := L) (ι := ι)) with
  | isClosed => exact IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))
  | mem X x =>
    constructor <;> rw [← mul_le_mul_iff_right₀ p, ← imAt_sheaf v a x, ← imAt_map, r.rk_imAt p, rkAt_eq _ _ _ x]
    · linarith [le_lenTo_sub ((sheaf X).map f) v (mul_pos e.1 p).le (mul_le_of_le_one_left p.le e.2.le), lenTo_nonneg ((sheaf X).map f) v (ε * a)]
    · exact lenTo_le _ _ p.le

theorem rk_tens_imAt {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) :
    a * rk ((imAt v a F).tens (imAt v a G)) = ∫ s in Ioc 0 a, (Nat.card ι - tail F v s) * (Nat.card κ - tail G v s) := by
  have i (H : L.Sheaf (ι × κ)) : Integrable _ _ := integrableOn_sub_tail H (Nat.card (ι × κ)) v 0 a
  rw [tens, ← Lax.map_left, ← Lax.map_right, eq_sub_of_add_eq' (rk_sup_add_inf ..), ← imAt_sup]
  simp only [mul_sub a, mul_add a, r.rk_imAt p, lenTo]
  rw [← integral_add (i _) (i _), ← integral_sub ((i _).fun_add (i _)) (i _)]
  simp only [tail_left_sup_right h, tail_left, tail_right, Nat.card_prod]; congr; ext; push_cast; ring

def images (S : Set Site) : Class (Loc v a) := .closure <|
  have o := (r.exists_order p.le).choose_spec
  { Mem {ι} _ Z := ∃ F, Lies S F ∧ (ideal (r.exists_order p.le).choose).pow ι ≤ F ∧ imAt v a F = Z
    top := ⟨⊤, by simp⟩
    inf := by rintro _ _ _ _ ⟨F, h, l, rfl⟩ ⟨G, h', l', rfl⟩; exact ⟨_, (Lies S).inf h h', le_inf l l', r.imAt_inf p o le_rfl F l'⟩
    map := by
      rintro _ _ _ _ f _ ⟨F, h, l, rfl⟩
      exact ⟨F.map f ⊔ _, (Lies S).sup ((Lies S).map h) ((Lies S).pow (lies_ideal _)), le_sup_right, by simp [r.imAt_ideal p o, twistAt_eq_bot p le_rfl]⟩
    comap := by rintro _ _ _ _ f _ ⟨F, h, l, rfl⟩; exact ⟨_, (Lies S).comap h, (pow_le_comap _ f).trans (comap_mono f l), r.imAt_comap p o le_rfl f l⟩ }

@[elab_as_elim] theorem images_induction {P : (Loc v a).Sub ι → Prop} {Z} (z : images r p S Z) (c : IsClosed {Z | P Z}) (h : ∀ F, Lies S F → P (imAt v a F)) : P Z :=
  Class.closure_induction z c fun _ ⟨F, f, _, e⟩ => e ▸ h F f

theorem images_redAt {X : L.Sub ι} (o : On S X) : images r p S (redAt v a X) :=
  map_mem_closure (redAt v a).continuous (Splitting.mem_closure_on o) fun X x => ⟨sheaf X ⊔ _, (Lies S).sup (lies_sheaf x.2) ((Lies S).pow (lies_ideal _)), le_sup_right,
    by simp [r.imAt_ideal p (r.exists_order p.le).choose_spec, twistAt_eq_bot p le_rfl, x.1]⟩

theorem abs_rk_tens_sub_le {Z : (Loc v a).Sub ι} {Z' : (Loc v a).Sub κ} (z : images r p S Z) (z' : images r p Sᶜ Z') (h : IsLayer a 0 (ε * a)) :
    |rk (Z.tens Z') - rk (layerAt v h Z) * rk Z'| ≤ Nat.card κ * (rk Z - rk (layerAt v h Z) + Nat.card ι * ε) := by
  refine images_induction r p z (isClosed_le (by fun_prop) (by fun_prop)) fun F f => images_induction r p z' (isClosed_le (by fun_prop) (by fun_prop)) fun G g => ?_
  have := abs_integral_sub_le F G h.pos (by simpa using h.le) (r.rk_imAt h.pos F)
  rw [← rk_tens_imAt r p (Lies.apart_compl f g), ← r.rk_imAt p, ← r.rk_imAt p, mul_left_comm _ a, ← mul_sub, abs_mul, abs_of_pos p] at this
  rw [r.layerAt_imAt, ← mul_le_mul_iff_right₀ p]; linarith

theorem abs_rk_expr_sub_le {X : L.Sub ι} (o : On S X) (f : Mat ι μ) (g : Mat ι ν) {Z : (Loc v a).Sub κ} (z : images r p Sᶜ Z) (e : ε ∈ Ioo 0 1) :
    let N (b : ℝ) := redAt v b X ⊓ ker f
    |rk (((N a).map g).tens Z) - rk ((N (ε * a)).map g) * rk Z| ≤ Nat.card κ *
      (rk ((N a).map g) - rk ((N (ε * a)).map g) + 2 * (rk (N (ε * a)) - (rk (N a) - (1 - ε) * rk (N ((1 - ε) * a))) / ε) + Nat.card ν * ε) := by
  intro N
  have h : IsLayer a 0 (ε * a) := .lower (mul_pos e.1 p) (mul_le_of_le_one_left p.le e.2.le)
  have k : IsLayer a (ε * a) ((1 - ε) * a) := ⟨h.pos.le, mul_pos (sub_pos.2 e.2) p, by linarith⟩
  have le {s b} (h : IsLayer a s b) : layerAt v h (N a) ≤ N b :=
    ((layerAt v h).inf_le ..).trans (inf_le_inf (by simp) (((layerAt v h).comap_le ..).trans (by simp)))
  have onto : (rk (N a) - (1 - ε) * rk (N ((1 - ε) * a))) / ε ≤ rk (layerAt v h (N a)) := by
    have h1 := rk_layerAt v h (N a); have h2 := rk_layerAt v k (N a)
    rw [twistAt_eq_bot p (t := _ + _) (by linarith)] at h2
    simp [twistAt_eq_top p le_rfl] at h1 h2
    rw [div_le_iff₀ e.1, ← mul_le_mul_iff_right₀ p]; linarith [mul_le_mul_of_nonneg_left (rk_mono (le k)) k.pos.le]
  have := abs_rk_tens_sub_le r p (Z := (N a).map g) (by have := images_redAt r p o; unfold N; in_class) z h
  rw [layerAt_map _ _ _ (by simp [twistAt_eq_top p le_rfl])] at this
  have d := excess_map_le₃ g (N (ε * a)) (layerAt v h (N a))
  rw [excess_of_ge₂ (le h), excess_of_ge₂ (Lin.Sub.map_mono g (le h))] at d
  have m := rk_mono (Lin.Sub.map_mono g (le h))
  have := rk_nonneg Z; have := rk_le_card Z
  rw [abs_le] at *; constructor <;> nlinarith

end Maass.Remote.Depth
