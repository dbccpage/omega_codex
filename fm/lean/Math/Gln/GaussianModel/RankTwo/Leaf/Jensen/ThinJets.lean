import Gln.GaussianModel.RankTwo.Leaf.Jensen.GenericPointsOfDiscs
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.HermiteInterpolation
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SignedVolume

noncomputable section
namespace RankTwoForms.Leaf.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset Polynomial Integers.Jensen
open GaussianFoundations.Motives (Qbar)

section
variable {abs : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean abs) {x : Qbar} {r : ℝ} (pos : 0 < r) (l : r ≤ 1) (h : abs x ≤ r⁻¹) {e : ℕ}

theorem coeff_le_gauss (f : Qbar[X]) (k) : abs (f.coeff k) ≤ gauss u 0 one_pos f := by simpa using (gauss_le_iff u 0 one_pos (f := f)).1 le_rfl k

include l h

theorem coeff_rem_le (f : Qbar[X]) (k) : abs ((f %ₘ (X - C x) ^ e).coeff k) ≤ gauss u x pos (f %ₘ (X - C x) ^ e) * r⁻¹ ^ e * r⁻¹ ^ e := by
  have d := degree_modByMonic_lt f ((monic_X_sub_C x).pow e)
  have one := (one_le_inv₀ pos).2 l
  generalize f %ₘ _ = q at d
  refine (coeff_le_gauss u q k).trans ?_
  nth_rw 1 [← sum_taylor_eq q x]
  refine sum_induction _ (gauss u 0 one_pos · ≤ _) (fun _ _ a b => (gauss_ultra ..).trans (max_le a b)) (by rw [map_zero]; positivity) fun n m => ?_
  have : n ≤ e := by simpa using (le_degree_of_mem_supp n m).trans ((degree_taylor ..).trans_le d.le)
  simp only [map_mul, map_pow, gauss_C, gauss_root, zero_sub, abs.map_neg]
  grw [(le_div_iff₀ (pow_pos pos n)).2 ((gauss_le_iff u x pos).1 le_rfl n), max_le h one, div_eq_mul_inv, ← inv_pow]
  gcongr

theorem gauss_cut_le (n : ℕ) : gauss u x pos (X ^ n %ₘ X ^ e) ≤ r⁻¹ ^ e := by
  have one := (one_le_inv₀ pos).2 l
  obtain k | k := le_total e n
  · rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow e)).2 (pow_dvd_pow _ k), map_zero]; positivity
  obtain rfl | k := k.eq_or_lt
  · rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow n)).2 dvd_rfl, map_zero]; positivity
  have : gauss u x pos X ≤ r⁻¹ := by simpa using (gauss_root u x pos (b := 0)).trans_le (max_le (by simpa) (l.trans one))
  grw [cut_eq_self (by simpa), map_pow, this]; gcongr

end

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K) (v : ℕ) {ε ε' T w w' t : ℝ}
  {f g : τ → Qbar[X]} {x : Qbar}

local notation "Q" => Width.N τ

theorem isAdic : IsAdic V.polys.toActs V.p V.abs 𝒜.sites := ⟨V.ultra, V.abs_p, V.models.sites ▸ V.polys.on, V.integral⟩

def multiples (ε : ℝ) (f : τ → Qbar[X]) : K.Mod (Fin v) := (sub.onMap ((V.polys.mul (Fin v) f).comp (V.polys.cut _ ε))).image (ball 0)

variable {v}

theorem lies_multiples (p : IsPoly Adm f) : Lies 𝒜.sites (multiples V v ε f) := by
  rw [multiples, Lin.Map.image, ← Hom.map_graph]
  exact Class.relImage _ (lies_sub.2 (((isAdic V).on_oper (.mul p)).comp ((isAdic V).on_oper (.jet (by simp) _)))) (by simp)

theorem le_sup_zeros (p : 0 ≤ ε) {Y Z : K.Mod (Fin v)} : Y ≤ Z ⊔ sub (V.emb (𝒜.zeros v x ε)) ↔
    (sub.onMap (V.polys.rem (Fin v) (Width.root Q x ε))).image Y ≤ (sub.onMap (V.polys.rem (Fin v) (Width.root Q x ε))).image Z := by
  rw [V.models.zeros, Acts.kernel_eq _ (by simp) p, Acts.multiples, Acts.polys_eq_top _ (by simp), top_inf_eq, Lin.Map.image_le_iff, Lin.Map.preimage_image]; simp

theorem rem_comp (p : 0 ≤ ε) (p' : 0 ≤ ε') (m : IsMonic Adm Q f w) (l : ε' + w ≤ v) :
    (V.polys.rem (Fin v) (Width.root Q x ε)).comp ((V.polys.mul _ f).comp (V.polys.cut _ ε')) =
      V.polys.oper _ _ fun i q => f i * (q %ₘ X ^ Width.len Q ε' i) %ₘ Width.root Q x ε i := DFunLike.ext _ _ fun y => by
  have root : IsMonic Adm Q (Width.root Q x ε) ε := .root (by simp) p
  rw [← Acts.oper_rem_X_pow _ (root.rem.comp (.mul m.poly)), ← Acts.cut_eq,
    ← Acts.oper_mul _ root.rem m.poly m.degLe (Acts.jet_mem_polys _ (by simp) ε' y) p' (by simpa)]
  simp [Acts.rem]

theorem multiples_le_zeros (p : 0 ≤ ε) (m : IsMonic Adm Q f w) (l : ε + w ≤ v) (d : ∀ i, Width.root Q x ε i ∣ f i) :
    multiples V v ε f ≤ sub (V.emb (𝒜.zeros v x ε)) := by
  have root : IsMonic Adm Q (Width.root Q x ε) ε := .root (by simp) p
  rw [← bot_sup_eq (sub _), le_sup_zeros V p, multiples, ← Lin.Map.image_comp, ← Hom.onMap_comp, rem_comp V p p m l,
    Acts.oper_congr _ ((root.rem.comp (.mul m.poly)).comp (.cut _)) (S := fun _ _ => 0)
      (.of_forall fun i g => (modByMonic_eq_zero_iff_dvd (root.monic i)).2 ((d i).mul_right _))]; simp

theorem multiples_le_ball (p : IsPoly Adm f) (l : ∀ i, gauss V.ultra 0 one_pos (f i) ≤ 1) : multiples V v ε f ≤ ball 0 := by
  have e : gauss V.ultra 0 one_pos X = 1 := by simpa using gauss_root V.ultra 0 one_pos (b := 0)
  rw [multiples, Hom.onMap_comp, Lin.Map.image_comp, Acts.cut_eq]
  refine (Lin.Map.image_mono _ ((isAdic V).image_le (t := 0) (.cut _) (.of_forall fun i n k => ?_))).trans
    ((isAdic V).image_le (.mul p) (.of_forall fun i n k => (coeff_le_gauss V.ultra _ k).trans (by simpa [e] using l i)))
  rw [coeff_modByMonic_X_pow, coeff_X_pow]; split_ifs <;> simp

structure IsUnitAt (f : τ → Qbar[X]) (x : Qbar) (T t : ℝ) : Prop where
  bezout (ε : ℝ) : Bezout Adm (Width.root Q x ε) f
  le (i) (q : Qbar[X]) (e : ℕ) : gauss V.ultra x (V.radius_pos T) (f i) * gauss V.ultra x (V.radius_pos T) (q %ₘ (X - C x) ^ e) ≤
    gauss V.ultra x (V.radius_pos T) (f i * q %ₘ (X - C x) ^ e)
  val : ∃ a : τ → ℝ, (∀ i, gauss V.ultra x (V.radius_pos T) (f i) = V.radius (a i)) ∧ Tendsto (fun i => a i / τ.N i) τ.𝒰 (𝓝 t)

theorem isUnitAt {α : Type} {s : Finset α} {b : α → Qbar} {μ : α → ℝ} (p : ∀ k ∈ s, 0 ≤ μ k) (far : ∀ k ∈ s, V.radius T < V.abs (x - b k)) :
    IsUnitAt V (Width.equation Q s b μ) x T (∑ k ∈ s, μ k * V.valuation (x - b k)) := by
  have n (k m) : x - b k ≠ 0 := V.abs.pos_iff.1 ((V.radius_pos T).trans (far k m))
  refine ⟨fun _ => .root_equation (by simp) (by simp) (by simpa [sub_eq_zero] using n), fun _ _ _ => gauss_mul_rem_le _ _ _ _ far,
    fun i => ∑ k ∈ s, Width.len Q (μ k) i * V.valuation (x - b k), fun i => ?_, ?_⟩
  · rw [Width.equation, map_prod, Place.radius.eq_1 V (∑ _ ∈ _, _), ← sum_neg_distrib, Real.rpow_sum_of_pos (one_pos.trans V.one_lt_p)]
    refine prod_congr rfl fun k m => ?_
    rw [Width.root, map_pow, gauss_root, max_eq_left (far k m).le, ← V.radius_valuation (n k m), V.radius_pow, mul_comm]; rfl
  · simpa [sum_div, div_mul_eq_mul_div] using tendsto_finsetSum s fun k m => (Width.ratio_len Q (p k m)).mul_const (V.valuation (x - b k))

theorem multiples_le {a b} (p : 0 ≤ ε) (p' : 0 ≤ ε') (m : IsMonic Adm Q f w) (m' : IsMonic Adm Q g w') (l : ε' + w ≤ v) (l' : ε + w' ≤ v) (o : 0 ≤ T)
    (h : V.abs x ≤ V.radius (-T)) (u : IsUnitAt V f x T a) (u' : IsUnitAt V g x T b) (lt : t < a - b - (ε' + 2 * ε) * T) :
    multiples V v ε' f ≤ twist t (multiples V v ε g) ⊔ sub (V.emb (𝒜.zeros v x ε)) := by
  have root : IsMonic Adm Q (Width.root Q x ε) ε := .root (by simp) p
  obtain ⟨c, d, -, poly, bez⟩ := u'.bezout ε
  have op := ((root.rem.comp (.mul poly)).comp (.mul m.poly)).comp (.cut (Width.len Q ε'))
  have inv (i q) : g i * (d i * q) %ₘ Width.root Q x ε i = q %ₘ Width.root Q x ε i :=
    modByMonic_eq_of_dvd_sub (root.monic i) ⟨-c i * q, by linear_combination q * bez i⟩
  have small := (isAdic V).image_le (κ := Fin v) (t := t) op (by
    obtain ⟨⟨a, e, s⟩, b, e', s'⟩ := And.intro u.val u'.val
    refine (((s.sub s').sub (((Width.ratio_len Q p').add ((Width.ratio_len Q p).const_mul 2)).mul_const T)).eventually_const_le lt).mono fun i le n k => ?_
    have r : V.radius T ≤ 1 := V.radius_zero ▸ V.radius_le_radius.2 o
    have pos := V.radius_pos T
    rw [V.radius_neg] at h
    have := u'.le i (d i * (f i * (X ^ n %ₘ X ^ Width.len Q ε' i))) (Width.len Q ε i)
    rw [← Width.root, inv, Width.root] at this
    replace this := this.trans (gauss_rem_le ..)
    grw [map_mul, gauss_cut_le _ _ r h, e, e', ← le_inv_mul_iff₀ (V.radius_pos _)] at this
    grw [Width.root, coeff_rem_le V.ultra pos r h, this, ← Place.radius]
    simp only [← V.radius_neg, V.radius_pow, ← V.radius_add, V.radius_le_radius]
    have := Nat.cast_pos (α := ℝ).2 (τ.N_pos i)
    simp only [Width.N_val] at le; field_simp at le; linarith)
  have comp := (rem_comp V (x := x) p p' m l).trans (b := V.polys.oper ..) (c := Lin.Map.comp (V.polys.oper (Fin v) (Fin v) _) (V.polys.oper _ _ _)) <|
    DFunLike.ext _ _ fun y => .symm <| (Lin.Map.comp_apply ..).trans <| (V.polys.oper_oper_cut ((root.rem.comp (.mul m'.poly)).comp (.cut (Width.len Q ε))) op y).trans <|
      Acts.oper_ext _ fun i q => by
        rw [cut_cut_eq, min_eq_left (by simpa [Width.len_nat] using Width.len_mono Q (show ε ≤ v by linarith [m'.nonneg]) i),
          cut_eq_self ((degree_modByMonic_lt _ (root.monic i)).trans_le (by simp [Width.root])), ← inv i (f i * _)]
        exact modByMonic_eq_of_dvd_sub (root.monic i) (mul_sub (g i) _ _ ▸ (dvd_modByMonic_sub ..).mul_left _)
  rw [← rem_comp V p p m' l'] at comp
  grw [le_sup_zeros V p, multiples, ← Lin.Map.image_comp, ← Hom.onMap_comp, comp, Hom.onMap_comp, Lin.Map.image_comp, small, Hom.onMap_comp, Lin.Map.image_comp]
  refine Lin.Map.image_mono _ ?_
  simp only [multiples, Lin.Map.image, ← Hom.map_graph, Hom.map_relImage, twist_sub, twist_ball, add_zero, le_refl]

def ActsAs (H J : K.Mod (Fin v)) (Z : K.Sub (Fin v)) (t η : ℝ) : Prop := H ≤ twist (t - η) J ⊔ sub Z ∧ twist (t + η) J ≤ H ⊔ sub Z

theorem exists_jets (α : Type) (p : 0 < ε) (l : ε ≤ v) (o : 0 < T) : ∃ J : K.Mod (Fin v), J ≋ ball 0 ∧ Lies 𝒜.sites J ∧
    ∀ (s : Finset α) (b : α → Qbar) (μ : ℝ), 0 ≤ μ → ε + #s * μ ≤ v → ∃ H, Lies 𝒜.sites H ∧ (b = 0 → H ≤ ball 0) ∧
      (μ = ε → ∀ k ∈ s, H ≤ sub (V.emb (𝒜.zeros v (b k) ε))) ∧ ∀ x, V.abs x ≤ V.radius (-T) → (∀ k ∈ s, V.radius T < V.abs (x - b k)) →
        ActsAs H J (V.emb (𝒜.zeros v x ε)) (∑ k ∈ s, μ * V.valuation (x - b k)) (4 * ε * T) := by
  have one (x) : IsUnitAt V (fun _ => 1) x T 0 := isUnitAt V (s := (∅ : Finset α)) (b := 0) (μ := 0) (by simp) (by simp)
  refine ⟨multiples V v ε (fun _ => 1) ⊔ ball (4 * v * T), by within [multiples_le_ball V (v := v) (ε := ε) .one (by simp)],
    Class.sup _ (lies_multiples V .one) (by simp), fun s b μ p' l' => ?_⟩
  have m : IsMonic Adm Q (Width.equation Q s b fun _ => μ) (#s * μ) := by simpa using IsMonic.equation (s := s) (c := b) (R := Adm) (by simp) fun _ _ => p'
  refine ⟨multiples V v ε _, lies_multiples V m.poly, fun e => multiples_le_ball V m.poly (by simp [-map_zero, e, Width.equation, Width.root, V.abs.map_zero]),
    fun e k n => multiples_le_zeros V p.le m l' fun i => e ▸ dvd_prod_of_mem (fun k => Width.root Q (b k) μ i) n, fun x h far => ?_⟩
  have u := isUnitAt V (fun _ _ => p') far
  have deep := multiples_le V (t := -(4 * v * T)) p.le v.cast_nonneg .one .one (add_zero _).le (by simpa) o.le h (one x) (one x) (by nlinarith)
  rw [show multiples V v v (fun _ => 1) = ball 0 by
    simp [multiples, show V.polys.cut (Fin v) v = 1 from DFunLike.ext _ _ fun y => by simpa using (V.polys.mem_polys (x := y)).1 (by simp [Acts.polys_eq_top])]] at deep
  replace deep := (twist (4 * v * T)).mono deep
  simp only [Hom.map_sup, twist_sub, twist_twist, twist_ball, add_zero, add_neg_cancel, twist_zero] at deep
  refine ⟨(multiples_le V p.le p.le m .one l' (by simpa) o.le h u (one x) (by nlinarith)).trans (sup_le_sup_right ((twist _).mono le_sup_left) _), ?_⟩
  grw [deep, ← sup_assoc, sup_idem, Hom.map_sup, twist_sub]
  refine sup_le (twist_le_iff.2 ?_) le_sup_right
  rw [Hom.map_sup, twist_sub]
  exact multiples_le V p.le p.le .one m (by simpa) l' o.le h (one x) u (by nlinarith)

end RankTwoForms.Leaf.Jensen
