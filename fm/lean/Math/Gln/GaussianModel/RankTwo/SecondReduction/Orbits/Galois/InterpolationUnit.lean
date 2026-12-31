import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ProductOfQuotients
import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset ValuedField Polynomial
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {𝒜 : Line τ F} {s ε : ℝ}

theorem test_tens {V : K.Sub κ} {Y : K.Sub ι} {S} (v : On S V) (y : On Sᶜ Y) (f : Mat ι μ) (p : 0 < s) : test s (f.right κ) (V.tens Y) = rk V * test s f Y := by
  rw [test_eq_integral _ _ p, test_eq_integral _ _ p, ← lat_product_lat, ← product_map f, ← intervalIntegral.integral_const_mul]
  congr! 2
  rw [lead_lat_product _, Tensor.rk_tens (Point.on _ v) (by sites), Spec.rk_eq]

theorem test_le_sum {α : Type} {t : Finset α} {g : α → K.Map κ κ} {V : α → K.Sub κ} {Y : α → K.Sub ι} {S Γ} {D : K.Map κ κ} (f : Mat ι μ) (p : 0 < s)
    (one : ∑ a ∈ t, g a = 1) (oD : (On S).HasMap D) (y : ∀ a, On Sᶜ (Y a))
    (h : ∀ a ∈ t, (On S).HasMap (g a) ∧ (g a).act (ball 0) ≤ ball 0 ∧ rk (g a).range ≤ ε ∧ ∀ x ∈ V a, g a (D x) = 0) (l : ∀ a ∈ t, Γ ≤ times (V a) (Y a)) :
    test s (f.right κ) ((D.left ι).image Γ) ≤ ε * ∑ a ∈ t, test s f (Y a) := by
  have : lat ((D.left ι).image Γ) ≤ t.sup fun a => lat ((g a).range.tens (Y a)) := fun x m => by
    have e : ∑ a ∈ t, (g a).left ι = 1 := by ext x j; simpa using congr($one (fun i => x (i, j.2)) j.1)
    rw [show x = ∑ a ∈ t, sub.onMap ((g a).left ι) x by rw [← Lin.Map.sum_apply, ← Hom.onMap_sum, e]; simp]
    refine sum_mem fun a i => SetLike.le_def.1 (le_sup (f := fun a => lat ((g a).range.tens (Y a))) i) (Lin.Sub.mem_inf.2 ⟨?_, ?_⟩)
    · suffices (D.left ι).image Γ ≤ ((g a).left ι).preimage ((g a).range.tens (Y a)) from
        Lin.Map.mem_preimage.1 ((Hom.map_preimage ..).le (sub.mono this (Lin.Sub.mem_inf.1 m).1))
      refine Lin.Map.image_le_iff.2 ((l a i).trans (sup_le (fun x m => ?_) fun x m => ?_)) <;> rw [Lin.Map.mem_preimage, Lin.Map.mem_preimage]
      · convert zero_mem ((g a).range.tens (Y a)); ext j; simp [(h a i).2.2.2 _ (mem_left.1 m j.2)]
      · exact Lin.Sub.mem_inf.2 ⟨by simp, left_mem_right (On.indep_compl (h a i).1 (y a)) (left_mem_right (On.indep_compl oD (y a)) m)⟩
    · rw [Hom.onMap_left, Lin.Map.left_apply]
      exact mem_ball_iff.2 fun j => mem_ball_iff.1 ((h a i).2.1 (Lin.Map.mem_image.2
        ⟨_, mem_ball_iff.2 fun i => mem_ball_iff.1 (Lin.Sub.mem_inf.1 m).2 (i, j.2), rfl⟩)) j.1
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_test _ _ p, mul_sum, mul_sum]
  refine le_trans (len_mono (map_le_iff.2 (this.trans (Finset.sup_le fun a i => map_le_iff.1
    (le_sup (f := fun a => (lat ((g a).range.tens (Y a))).map (f.right κ)) i)))) le_rfl
    ((Within.of_le (Finset.sup_le fun _ _ => map_le_ball _ inf_le_right)).trans (by within))) ((len_finsetSup_le t _ _).trans (sum_le_sum fun a i => ?_))
  rw [← mul_test _ _ p, test_tens ((h a i).1.image (Class.top _)) (y a) f p]
  have := test_nonneg f (Y a) p.le
  gcongr; exact (h a i).2.2.1

variable (𝒜 K) in
structure Valuation where
  p : RayPrime
  emb : SitedFieldEmbedding F K
  polys : Polys τ K
  models : 𝒜.Models emb polys
  abs : AbsoluteValue Qbar ℝ
  ultra : IsNonarchimedean abs
  abs_p : abs p = (p : ℝ)⁻¹
  abs_ideal : ∀ a ∈ p.asIdeal, abs (intEmb a) < 1
  integral {a} {t : ℝ} : Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ u v, abs (a i u v) ≤ (p : ℝ) ^ (-(t * τ.N i))) →
    (ValuedField.sub (polys.act a).graph).relImage (ValuedField.ball 0) ≤ ValuedField.ball t

namespace Valuation
variable (V : Valuation K 𝒜)

theorem prime : V.p.1.Prime := V.p.2

theorem disc_le (t : ℚ) : disc V.abs V.p 0 t ≤ cofinite := le_cofinite_iff_eventually_ne.2 fun y => mem_iInf_of_mem y fun _ h =>
  sub_ne_zero.1 (V.abs.pos_iff.1 ((lt_max_of_lt_left (Real.rpow_pos_of_pos (Nat.cast_pos.2 V.prime.pos) _)).trans_eq h.symm))

theorem exists_abs (t : ℚ) : ∃ c ≠ 0, V.abs c = (V.p : ℝ) ^ (-t : ℝ) := by
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq ((V.p : Qbar) ^ t.num) t.pos
  have p := Real.rpow_pos_of_pos (Nat.cast_pos.2 V.prime.pos) (-t)
  suffices V.abs c = _ from ⟨c, V.abs.pos_iff.1 (this ▸ p), this⟩
  rw [← pow_left_inj₀ (by simp) p.le t.den_nz, ← map_pow, e, ← Real.rpow_mul_natCast (by simp), neg_mul, show (t * t.den : ℝ) = t.num from mod_cast t.mul_den_eq_num]
  simp [V.abs_p, Real.rpow_neg]

def Whole (x : τ → Qbar) : Prop := Adm x ∧ ∀ᶠ i in τ.𝒰, V.abs (x i) ≤ 1

theorem eventually_whole {P : τ → Qbar → Prop} (h : ∀ x, (∀ᶠ i in τ.𝒰, P i (x i)) → V.Whole x) : ∀ᶠ i in τ.𝒰, ∀ x, P i x → V.abs x ≤ 1 := by
  by_contra n
  obtain ⟨x, n⟩ := ((τ.𝒰.eventually_not.2 n).mono fun _ => not_forall₂.1).choice
  obtain ⟨i, a, b⟩ := (n.and (h x (n.mono fun _ h => h.1)).2).exists
  exact a.2 b

instance : PolyClosed V.Whole where
  congr h e := ⟨SumClosed.congr h.1 e, by filter_upwards [h.2, e] with i h e using e ▸ h⟩
  neg h := ⟨SumClosed.neg h.1, by simpa using h.2⟩
  long_sum {_ s f} p h := ⟨SumClosed.long_sum p fun x m => (h x m).1, (V.eventually_whole (P := fun i x => ∃ u ∈ s i, f i u = x) h).mono fun i h =>
    sum_induction _ (V.abs · ≤ 1) (fun _ _ a b => (V.ultra ..).trans (max_le a b)) (by simp) fun u m => h _ ⟨u, m, rfl⟩⟩
  one := ⟨RingClosed.one, by simp⟩
  mul h k := ⟨RingClosed.mul h.1 k.1, by filter_upwards [h.2, k.2] with i a b; grw [map_mul, a, b, one_mul]⟩
  choose s k := ⟨.choose s k, .of_forall fun _ => V.ultra.apply_natCast_le_one (by simp) (by simp)⟩

theorem powers {c} (h : V.abs c ≤ 1) : Powers V.Whole c := fun _ s => ⟨Powers.adm c s, .of_forall fun _ => by rw [map_pow]; exact pow_le_one₀ (by simp) h⟩

theorem act_le {T} (o : IsOper V.Whole T) : (V.polys.oper κ κ T).act (ball 0) ≤ ball 0 := by
  have := Fintype.ofFinite κ
  refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_ball_iff.2 fun k => ?_)
  rw [Acts.oper, ← Acts.map_op, Acts.op_apply]
  change (fun u : Unit => ∑ l, (_ : Unit → _) u) ∈ _
  rw [← Finset.sum_fn]
  refine sum_mem fun l _ => ?_
  have e := o.block.part (.monomials (.N τ) κ) (.monomials (.N τ) κ) k l
  generalize (Space.monomials (.N τ) κ).part (.monomials (.N τ) κ) (operMatrix _ _ T) k l = a at e ⊢
  refine V.integral (fun _ h => (e h).1) ((V.eventually_whole (P := fun i x => ∃ u v, a i u v = x) e).mono fun i h u v => by simpa using h _ ⟨u, v, rfl⟩) ?_
  rw [Hom.map_graph]; exact Lin.Map.mem_image.2 ⟨_, mem_ball_iff.1 m l, rfl⟩

def dilate {v : ℕ} (c : Qbar) (Γ : F.Sub (Fin v × ι)) : K.Sub (Fin v × ι) := ((V.polys.affine (Fin v) c 0).left ι).image (V.emb Γ)

theorem test_dilate_le {α : Type} {t : Finset α} {x : α → Qbar} {c} {v : ℕ} {Y : α → F.Sub ι} {Γ} (f : Mat ι μ) (p : 0 < s) (q : 0 ≤ ε) (c0 : c ≠ 0)
    (mass : #t * ε = v) (unit : ∀ a ∈ t, V.abs (x a) = V.abs c) (apart : (t : Set α).Pairwise fun a b => V.abs (x a - x b) = V.abs c)
    (y : ∀ a, On 𝒜.sitesᶜ (Y a)) (l : ∀ a ∈ t, Γ ≤ times (𝒜.zeros v (x a) ε) (Y a)) :
    test s (f.right _) (V.dilate c Γ) ≤ ε * ∑ a ∈ t, test s f (V.emb (Y a)) := by
  have w (a) (m : a ∈ t) : Powers V.Whole (x a / c) := V.powers (by simp [unit a m, c0])
  obtain ⟨T, o, e⟩ := exists_hermite_opers (n := fun _ => (Width.N τ).len ε) w (fun _ _ => Width.short_len ..) (apart.mono' fun a b h =>
    ⟨fun e => by simp [(div_left_inj' c0).1 e, eq_comm (a := (0 : ℝ)), c0] at h, V.powers (by simp [← sub_div, h, c0])⟩)
  have oT (a m) : IsOper Adm (T a) := (o a m).mono fun _ => And.left
  have op (a m) := (oT a m).comp (.jet (.adm (x a / c)) ((Width.N τ).len ε))
  refine test_le_sum (g := fun a => V.polys.oper _ _ fun i p => T a i (taylor (x a / c) p %ₘ X ^ (Width.N τ).len ε i)) (V := fun a => V.emb (𝒜.zeros v (x a) ε))
    f p ?_ (V.polys.on_oper (.affine (.adm _) (.adm _))) (fun a => V.emb.on (V.models.sites ▸ y a))
    (fun a m => ⟨V.polys.on_oper (op a m), V.act_le ((o a m).comp (.jet (w a m) _)), ?_, fun z k => ?_⟩) fun a m => by simpa [times] using V.emb.mono (l a m)
  · rw [← Acts.oper_sum _ op, ← V.polys.oper_id]
    exact DFunLike.ext _ _ fun z => V.polys.oper_congr_on (v := v) (.sum op) .id (by simp [Acts.polys_eq_top])
      (by simpa [← mass, Width.Ratio, mul_div_assoc] using ((Width.N τ).ratio_len q).const_mul (#t : ℝ)) (.of_forall e)
  · refine le_trans (rk_mono (Lin.Map.image_le_iff.2 fun z _ => ?_)) (((V.polys.oper (Fin v) (Fin v) (T a)).rk_image_le (V.polys.polys _ ε)).trans
      ((V.polys.rk_polys_eq_min q).trans_le (min_le_left ..)))
    exact Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, V.polys.jet_mem_polys (.adm _) ε z, V.polys.oper_jet (oT a m) (.adm _) ε z⟩)
  rw [V.models.zeros, Polys.kernel_eq_ker, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at k
  have := V.polys.oper_jet (κ' := Fin v) ((op a m).comp ((IsOper.affine (.adm c) (.adm 0)).comp (.taylor (.adm (-x a))))) (.adm (x a)) ε z
  rw [k, map_zero] at this
  rw [this, V.polys.oper_affine (op a m) (.adm _) (.adm _)]
  refine DFunLike.congr_fun (V.polys.oper_congr ((op a m).comp (.affine (.adm _) (.adm _))) (.of_forall fun i g => congrArg _ ?_)) z
  rw [(taylor_div_mod (x a) ..).2, taylor_taylor, neg_add_cancel, taylor_zero]
  obtain ⟨h, e⟩ := dvd_modByMonic_sub g ((X - C (x a)) ^ (Width.N τ).len ε i)
  refine (modByMonic_eq_of_dvd_sub (monic_X_pow _) ?_).symm
  rw [← map_sub, ← sub_comp, e]
  simp only [taylor_apply, mul_comp, pow_comp]
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp [mul_div_cancel₀ _ c0])) _).mul_right _

def loss {v : ℕ} (c : Qbar) (s : ℝ) (f : Mat ι μ) (Γ : F.Sub (Fin v × ι)) : ℝ := rk (Γ.map (f.right _)) - test s (f.right _) (V.dilate c Γ)

theorem rk_map_dilate {v c} (c0 : c ≠ 0) (f : Mat ι μ) (Γ : F.Sub (Fin v × ι)) : rk ((V.dilate c Γ).map (f.right _)) = rk (Γ.map (f.right _)) := by
  have i : Function.LeftInverse (V.polys.affine (Fin v) c⁻¹ 0) (V.polys.affine (Fin v) c 0) := fun x => by simp [Acts.affine_affine, c0]
  rw [← V.emb.rk_eq, ← Lin.Map.rk_image_eq _ (V.emb _) (injective_left i.injective), Hom.map_map]
  congr 1; ext; simp only [dilate, Lin.Map.mem_image, Lin.Sub.mem_map, exists_exists_and_eq_and, Pure.left_comm]

end Valuation
end RankTwoForms.Integers.Orbits.Galois
