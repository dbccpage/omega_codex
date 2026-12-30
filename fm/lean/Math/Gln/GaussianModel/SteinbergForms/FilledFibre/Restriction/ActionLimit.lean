import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Quotient
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.MatrixCopies

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {A : Leaf.Annulus} {ι : Type} {Z : Levels C 𝒰 out} {W : Walls m} {D E F : Divisor (m + 1)} {u v : I → Bop K} {a c : I → G × Pt (m + 1) → Bop K}
open Limit (Null Trim)

variable (R : Z.Orders) {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (e : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) (V : ValuedPow 𝒰 1 K) [IsScaled V] [m.AtLeastTwo]

instance instAtLeastTwoHAddNatOfNat : (m + 1).AtLeastTwo := ⟨Nat.AtLeastTwo.prop.step⟩

theorem value_limFun (f : Z.stages.Fine a) (h : limFun V a ∈ ((R.twigs e).fibre V).forms F) : ((R.twigs e).fibre V).gauss.value (limFun V a) = Z.stages.value V (1, 0) a := by
  have o : Off (C.room 4) (limFun V a) := Stages.Twigs.off V f.off
  obtain ⟨p, u, op, q, mq, oq, eq⟩ := Source.exists_fraction ((R.twigs e).ore V) (C.countable 4) h o
  obtain ⟨⟨p', rp, ep, vp⟩, q', rq, eq', vq⟩ := And.intro (Z.stages.exists_val V u.mem op) (Z.stages.exists_val V mq oq)
  refine congrFun (Source.value_cancel (Y := (R.twigs e).source V) (y := (Z.stages.value V · a)) u op
    ((Source.ratio_mul_value ((R.twigs e).ore V) h o ⟨_, u.mem⟩ ⟨_, mq⟩ op oq eq).trans (vq.trans (.trans (funext fun v => ?_) (congrArg _ vp.symm))))) (1, 0)
  have fp := Z.stages.fine rp; have fq := Z.stages.fine rq
  have two {a c} (φ : Bop K → Bop K → Bop K) (o : ∀ {S x y}, x.On S → y.On S → (φ x y).On S) (l : ∀ {u v : I → Bop K}, Limited 𝒰 u → Limited 𝒰 v → Limited 𝒰 fun i => φ (u i) (v i)) :
      Z.stages.Fine a → Z.stages.Fine c → Z.stages.Fine fun i x => φ (a i x) (c i x) := fun ⟨⟨_, s, x⟩, a, W, h⟩ ⟨⟨_, t, y⟩, b, W', k⟩ => by
    classical exact ⟨⟨_, s.union t, fun _ _ => o ((x ..).mono le_sup_left) ((y ..).mono le_sup_right)⟩, fun _ _ => o (a ..) (b ..), W ∪ W',
      fun x i => l (h x (points_anti le_sup_left i)) (k x (points_anti le_sup_right i))⟩
  have fm : Z.stages.Fine (a * p') := two (· * ·) .mul .mul f fp
  have fd : Z.stages.Fine (a * p' - q') := two (· - ·) .sub .sub fm fq
  have z : ∀ᶠ x in Z.stages.large V, limFun V (a * p' - q') x = 0 := by
    filter_upwards [Z.stages.limFun_add V fd fq, Z.stages.limFun_mul V f fp, eq, ep, eq'] with x l k e p q
    rwa [sub_add_cancel, ← k, Pi.mul_apply, ← p, ← Pi.mul_apply (limFun V a), e, q, Pi.add_apply, add_eq_right] at l
  have : Z.stages.value V v (a * p' - q') = 0 := norm_le_zero_iff.1 <| Bop.norm_le_of_forall le_rfl fun t _ => Bop.deep_iff.1 <| Limit.deep_of_lenIn fun s => by
    rw [Z.stages.lenIn_value V v fd, Weight.congr_ae (g := fun _ => 0) _ ((z.filter_mono (Z.stages.ae_le_large V v)).mono fun _ e => by simp [e, lenIn])]; simp
  rw [Pi.mul_apply, ← Z.stages.value_mul V v f fp, ← sub_add_cancel (a * p') q', Z.stages.value_add V v fd fq, this, zero_add]

theorem Under.sharp (H : Under A ι Z) [Fence W] (kept : Kept C 𝒰 A a) (h : ((R.twigs e).fibre V).Integral (E - D) (limFun V a)) (d : D ∈ poles W) (pe : E ∈ poles W)
    (pf : F ∈ poles W) (l : E ≤ F) (s : H.Sends W D F a) : ∃ v, Limited 𝒰 v ∧ H.germs.Acts (pts G 𝒰 A W) a (fun _ => D) (fun _ => E) 1 v ∧
      (∀ i, Z.stages.proj E i * v i = v i ∧ v i * Z.stages.proj D i = v i) ∧ (∀ t < 0, ∀ᶠ i in 𝒰, Deep t (v i)) ∧
        (Z.stages.frame D).magnusAuxiliaryRingMap V (Z.stages.frame E) v = ((R.twigs e).fibre V).act D E (limFun V a) := by
  have := Z.stages.unbounded; have f := H.fine kept
  have o : Off (C.room 4) (limFun V a) := Stages.Twigs.off V f.off
  have jet (N) : (Z.stages.jet V (1, 0) E N).comp _ = (Limit.rep _ (Z.stages.value V (1, 0) a)).comp (Z.stages.jet V (1, 0) D N) :=
    value_limFun R e V f h.mem ▸ ((R.twigs e).fibre V).gauss.jet_act N h.mem o
  have int := ((R.twigs e).fibre V).act_le h o
  have one : (Z.stages.one V E).comp (((R.twigs e).fibre V).act D E (limFun V a)) = ((R.twigs e).fibre V).act D E (limFun V a) :=
    (((R.twigs e).all V).carries h.mem o).proj
  generalize ((R.twigs e).fibre V).act D E (limFun V a) = M at jet int one ⊢
  have P (D) := (Z.stages.frame D).limited
  have idem (D i) := (Z.stages.isProj D i).idem
  obtain ⟨u, lu, mu⟩ : ∃ u, Limited 𝒰 u ∧ (Z.stages.frame D).magnusAuxiliaryRingMap V (Z.stages.frame E) u = M := by
    have x := (Z.stages.limited_jets (1, 0) f E).mul (Z.stages.limited_read (1, 0) D E)
    have y := ((Z.stages.limited_lift (1, 0) E).mul (Z.stages.jets (1, 0) E).limited).mul x
    refine ⟨_, y, ((Z.stages.frame D).magnus_limitOperator_comp V (Z.stages.jets (1, 0) E) _ x (Z.stages.limited_lift (1, 0) E)).symm.trans ?_⟩
    exact (congrArg _ ((Z.stages.magnus_limitOperator_mix_mul V _ _ f (Z.stages.limited_read (1, 0) D E) E).trans (jet E).symm)).trans
      (congr(Lin.Map.comp $(Z.stages.basis_comp_jet V (1, 0) E) M).trans one)
  have null {F v w} (x : Limited 𝒰 v) (y : Limited 𝒰 w) (h : (Z.stages.frame D).magnusAuxiliaryRingMap V (Z.stages.frame F) v = (Z.stages.frame D).magnusAuxiliaryRingMap V (Z.stages.frame F) w) (t) :
      Null 𝒰 Z.copies t (Z.stages.proj F * v * Z.stages.proj D - Z.stages.proj F * w * Z.stages.proj D) := by
    have := (Z.stages.frame D).tendsto_len V (Z.stages.frame F) (x := v - w) (x.sub y) t
    rw [Limit.Blow.magnus_limitOperator_sub V _ _ x y, h, sub_self] at this; rw [← sub_mul, ← mul_sub]; simpa [Limit.Null] using this
  have proj {D} (u) : H.germs.Acts (pts G 𝒰 A W) 1 (fun _ => D) (fun _ => D) u (Z.stages.proj D * u) :=
    H.acts_of_vanish ⟨1, .one, fun _ _ _ => .of_forall fun _ => by simpa [mul_smul, Level.Sec.fn_top] using .zero⟩
  have right {F v} (h : H.germs.Acts (pts G 𝒰 A W) a (fun _ => D) (fun _ => F) (Z.stages.proj D * 1) v) : H.germs.Acts (pts G 𝒰 A W) a (fun _ => D) (fun _ => F) 1 v :=
    mul_one a ▸ h.mul (proj 1) (fun x i => kept.limited x (pts_coords i)) kept.off
  obtain ⟨⟨w, lw, s⟩, J, lJ, incl⟩ := And.intro s (H.incl l pe pf)
  have eq : (Z.stages.frame D).magnusAuxiliaryRingMap V (Z.stages.frame F) w = (Z.stages.frame D).magnusAuxiliaryRingMap V (Z.stages.frame F) (J * u) := by
    rw [← Limit.Blow.one_comp V _ _ lw, ← Limit.Blow.one_comp V _ _ (x := J * u) (lJ.mul lu)]
    refine Z.stages.eq_of_jet V (v := (1, 0)) ?_
    rw [Z.stages.jet_comp V _ _ lw, Z.stages.jet_comp V _ _ (x := J * u) (lJ.mul lu), Z.stages.magnus_limitOperator_jets_read_mul V _ _ (x := 1) (H.acts_scene H.points_subset s) f (.const 1) lw,
      Z.stages.magnus_limitOperator_jets_read_mul V _ _ (y := J * u) (H.acts_scene H.points_subset (one_mul u ▸ incl.right lu)) Z.stages.fine_one lu (lJ.mul lu), ← Z.stages.jet_comp V _ _ lu, mu, jet, mul_one,
      show Z.stages.value V (1, 0) 1 = 1 from (Z.stages.value_const V _ fun _ => 1).trans (by simp), _root_.map_one]
    rfl
  have lv := ((P E).mul lu).mul (P D)
  obtain ⟨τ, T, deep⟩ := (Limit.eventually_trim.and (Limit.eventually_integral (k := Z.copies) (a := Z.stages.proj E * u * Z.stages.proj D) fun t p =>
    len_of_le (mu ▸ int |>.trans (ball_le_ball p.le)) ▸ (Z.stages.frame D).tendsto_len V (Z.stages.frame E) lu t)).exists
  obtain ⟨S, cS, oS⟩ := lv.1
  obtain ⟨g, fix, sites⟩ := Limit.exists_perms cS τ
  replace deep (t p) := (deep t p).mono fun i d => show Deep t ((Z.stages.proj E * u * Z.stages.proj D) i * g i • τ i) by
    simpa only [Pi.mul_apply, smul_mul' _ _ (τ i), (oS i).fixed (fix i)] using d.perm (g i)
  replace T := T.perm g
  have lτ : Limited 𝒰 (fun i => g i • τ i) := ⟨sites, _, .of_forall T.deep⟩
  have gap (t) : Null 𝒰 Z.copies t (Z.stages.proj E * u * Z.stages.proj D - Z.stages.proj E * u * Z.stages.proj D * (fun i => g i • τ i) * Z.stages.proj D) :=
    Z.null_of_rank (lv.sub ((lv.mul lτ).mul (P D))).exists_le.choose_spec T.null <| .of_forall fun i => Bop.small_of_rank <| le_trans
      (le_of_eq (by simp only [mul_sub, sub_mul, mul_one, Pi.sub_apply, Pi.mul_apply, mul_assoc _ _ (Z.stages.proj D i), idem]))
      ((Bop.rank_mul_le_left _ (Z.stages.proj D i)).trans (Bop.rank_mul_le_right (Z.stages.proj E i * u i * Z.stages.proj D i) (1 - g i • τ i)))
  refine ⟨_, (lv.mul lτ).mul (P D), right ?_, fun i => ⟨by simp only [← mul_assoc, idem], by simp only [mul_assoc, idem]⟩,
    fun t p => (deep t p).mono fun i d => d.mul (Z.stages.isProj D i).deep, ?_⟩
  · have a := (s.right (P D)).trans (proj _); rw [one_mul, ← mul_assoc] at a
    have c := (incl.right (c := u * Z.stages.proj D) (lu.mul (P D))).trans (proj _); rw [one_mul, ← mul_assoc J, ← mul_assoc] at c
    rw [mul_one]
    exact (((a.trans (H.acts_of_null pf (null (w := J * u) lw (lJ.mul lu) eq))).trans c.symm).trans (mul_assoc (Z.stages.proj E) u _ ▸ proj _)).trans (H.acts_of_null pe gap)
  · refine (sub_eq_zero.1 ((Limit.Blow.magnus_limitOperator_sub V _ _ lv ((lv.mul lτ).mul (P D))).symm.trans (Limit.Blow.magnus_limitOperator_eq_zero_of_tendsto V _ _ (lv.sub ((lv.mul lτ).mul (P D))) gap))).symm.trans ?_
    exact (Limit.Blow.mag_mul_right V _ _ ((P E).mul lu)).trans ((Limit.Blow.mag_mul_left V _ _ lu).trans mu)

end SteinbergForms.Filling.Stokes
