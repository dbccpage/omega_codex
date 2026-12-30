import Gln.GaussianModel.RationalPoints.Construction.Peeling.MixtureDirections
import Gln.GaussianModel.RationalPoints.Construction.Family.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {ι J : Type} [Finite ι]
  [Finite J] {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral] [c.spectrum.Growth] {V : Vars c} {Y Y' : (Fam (J → M k) L).Sub ι} {t : J → ℤ}

variable (k ι J c) in
abbrev Fibres.family : Fibres ι c ((Fam (J → M k) L).Sub ι) where
  Pt := J → M k
  l := Construction.general _
  fib := Lin.Sub.fibre
  fib_sup := Fam.fibre_sup
  fib_inf := Fam.fibre_inf
  fib_rk := Fam.fibre_rk
  exists_on := Fam.exists_on
  exists_const A := ⟨_, Fam.fibre_const _ A⟩
  exists_copy g X := ⟨_, Fam.fibre_copy X g⟩
  exists_ev {V _} D h := ⟨_, Fam.fibre_fam (V.ev D) h⟩
  exists_tr {V _} y D h := ⟨_, Fam.fibre_fam (V.tr y D) h⟩
  exists_back {V X y D A} h := by
    have : (V.tr y D).range.HasScalars k := ⟨fun a => ⟨_, V.Mov.scalar a, Vars.tr_rat (V.Rat.scalar a)⟩⟩
    have : (V.tr y D).symm.KeepsScalars k := PHom.keepsScalars_of_fixed _ V.Rat (fun _ _ _ h => ⟨_, V.moving_of_rational h, Vars.tr_rat h⟩) fun _ h => by
      simpa only [Vars.tr_rat h] using (V.tr y D).symm_apply_apply (V.moving_of_rational h)
    exact ⟨_, (h.and (Fam.fibre_fam (V.tr y D).symm (h.mono fun _ h => ⟨_, h.1, h.2.symm⟩))).mono fun _ h => by rw [h.2, h.1.2, PartialRankEmbedding.symm_apply_apply _ h.1.1]⟩
  exists_Γ {_ X} h := ⟨_, Fam.fibre_of ((Fam.isFamily X).Γ (h.mono fun _ => And.left) (h.mono fun _ => And.right))⟩

local notation "𝔣" => Fibres.family k ι J c
open Peel.Fibres hiding general

instance : Gridded 𝔣 where
  exists_h0 {X Y} h := (Fam.isFamily X).exists_h0 (c := c) (Fam.isFamily Y) (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1) (h.mono fun _ h => h.2.2)
  grid {V D F X Y Q w η} ℓ f a b _ o q l p := by
    filter_upwards [Grid.eventually_excess_moving_pole_le f (Fam.isFamily X) (Fam.isFamily Y) a b o q p, Grid.rk_le_pole f (Fam.isFamily X) (Fam.isFamily Y) a b o q ℓ p] with g E K
    exact E.and (eventually_countable_forall.2 fun m => eventually_imp_distrib_left.2 fun n => by simpa using K (.range m) ∅ (by simp) (by simpa) w l)

@[simp] theorem Fibres.family_const (A) : Fibres.const 𝔣 A = Fam.const _ A := (is_const 𝔣 A).eq ⟨Fam.fibre_const _ A⟩ (.of_forall fun _ => rfl)
theorem Fibres.family_deg (x) : Fibres.deg 𝔣 V x = V.famDeg x := by unfold Fibres.deg Fibres.common; rfl
theorem Fibres.family_probe_eq_degreeAlongProbe (x) : Fibres.probe 𝔣 V x = V.degreeAlongProbe _ ι x := Deg.ext rfl (family_deg x)

theorem deg_le_const (h : Fam.Fin t Y) (A) : Fam.deg t Y ≤ Fam.deg t (Y ⊓ Fam.const _ A) ∧ Fam.deg t Y ≤ Fam.deg t (Y ⊔ Fam.const _ A) := by
  have := Fam.deg_super h (Fam.fin_const A)
  rw [Fam.deg_const, add_zero] at this
  exact ⟨this.trans (add_le_of_nonpos_left Fam.deg_nonpos), this.trans (add_le_of_nonpos_right Fam.deg_nonpos)⟩

section
variable {β : Type} [Fintype β] {u : β → M k → k} {S : Finset (M k)} {a : ℤ} (base : IsBasis u a) (pos : 0 < a) (big : a < S.card)

theorem cut_inf (A B : M k → L.Sub ι) : (Curve.cut u S fun p => A p ⊓ B p) = Curve.cut u S A ⊓ Curve.cut u S B := by ext; simp [forall_and]

include base pos big

theorem cut_pow (Q : L.Sub Unit) : (Curve.cut u S fun _ => Q.pow ι) = Q.pow _ := by
  have h := Fam.rk_cut_of_scales (J := Empty) 0 (Y := Fam.const _ ⊤) (Y' := Fam.const _ (Q.pow ι)) (scales_pow k ι (bot_le (a := Q))) (by
    filter_upwards [Fam.fibre_const (Empty → M k) (⊤ : L.Sub ι), Fam.fibre_const (Empty → M k) (Q.pow ι)] with _ a b; rw [a, b]; simp) base pos big
  have e (A : L.Sub ι) : (Curve.cut u S fun _ => Fam.const (Empty → M k) A) = Fam.const _ (Curve.cut u S fun _ => A) := by simp [Curve.cut]
  simp only [Fam.shift, Fam.pull_const, e, Emb.rk_eq] at h
  refine (eq_of_le_of_rk_le (Finset.le_inf fun p _ x m => ?_) ?_).symm
  · exact mem_scalarComap.2 (mem_pow.2 fun i => by simpa [Finset.sum_fn, Pi.smul_def, act_evalAt] using sum_mem (t := .univ) fun b _ => smul_mem Q (u b p) (mem_pow.1 m (b, i)))
  · rw [show (Curve.cut u S fun _ => (⊤ : L.Sub ι)) = ⊤ by simp [Curve.cut], ← base.card_eq pos] at h; simp [Curve.cut] at h ⊢; linarith

theorem rk_cut_sec {F : Axis c} {A : (J → M k) → L.Sub ι} {w} (l : w ≤ F.width) (o : ∀ᶠ p in general _, F.Off (A p)) (h : HasGeneralFibres 𝔣 Y fun p => F.Γ (A p) ⊓ (F.T w).pow ι) :
    ∀ᶠ p in general _, F.width * rk (Curve.cut u S fun z => Fam.shift t z Y) = h0 ⊥ (Curve.cut u S fun z => A (move t z p)) w := by
  filter_upwards [Fam.fibre_rk (Curve.cut u S fun z => Fam.shift t z Y), Fam.fibre_cut_shift t u Y S,
    S.eventually_all.2 fun z _ => (Morphism.general (by fun_prop) (move_surjective t z)).eventually (o.and h.1)] with p r e h
  rw [← r, e, ← F.rk_Γ_T (A := Curve.cut u S fun z => A (move t z p)) (Class.finsetInf _ fun z m => Class.kcomap _ (h z m).1) l, ← cut_pow base pos big]
  congr 2
  simp only [Curve.cut, F.Γ_finsetInf, F.Sections_scalarComap]
  exact (Finset.inf_congr rfl fun z m => congrArg _ (h z m).2).trans (cut_inf ..)

end

theorem deg_of_cuts {b : ℝ} (z : 0 < b) (r : rk Y' = b * rk Y) (f : Fam.Fin t Y) (h : ∀ (D : M k →₀ ℤ) (S : Finset (M k)), D.degree < S.card → 0 < D.degree →
    rk (Curve.cut (secBasis D) S fun z => Fam.shift t z Y') = b * rk (Curve.cut (secBasis D) S fun z => Fam.shift t z Y)) :
    Fam.Fin t Y' ∧ b * Fam.deg t Y ≤ Fam.deg t Y' := by
  by_contra! n
  obtain ⟨D, S, big, pos, l⟩ := Fam.exists_cut_lt n
  rw [h D S big pos, r] at l
  linarith [mul_le_mul_of_nonneg_left (Fam.deg_le_cut f (isBasis_sec D) S) z.le]

variable (k ι c t) in
@[simps! D_C D_d] def Direction.vector (s : Finset (Axis c)) : Direction 𝔣 s :=
  let O : Direction 𝔣 s := .mix (σ := Empty) nofun nofun nofun
  have o {V X} (h : Fibres.IsAmbientSubsheaf 𝔣 V X) : (O.D V).C X := ⟨h, nofun⟩
  have layer (p : Spectator c) (A X) : Fibres.times 𝔣 p A X ⊔ Fam.const _ (p.lo.pow ι) = Fam.const _ (p.lo.pow ι) ⊔ X ⊓ Fam.const _ (p.hi.pow ι) := by
    simp only [Fibres.times, family_const, Hom.map_inf]; order
  { D V := (Fam.toDeg k ι L t).restrict (Fibres.IsAmbientSubsheaf 𝔣 V) (O.D V).bot.1 (fun x y => ((O.D V).sup (o x) (o y)).1) (fun x y => ((O.D V).inf (o x) (o y)).1) isClosed_sh
    sh h := h.2
    const h l := ⟨family_const (c := c) (k := k) (J := J) (ι := ι) _ ▸ Fam.fin_const _, (O.const h l).1⟩
    bounded V := ⟨0, ⟨by rw [family_const]; exact Fam.fin_const _, (O.amb V).1⟩, le_rfl, fun _ => by
      simpa only [Deg.restrict_d, Fam.toDeg_d, family_const, Fam.deg_const, zero_mul, add_zero] using Fam.deg_nonpos⟩
    copy {V W g e X} a b h := by
      have := Fam.of_scales t (scales_rank_one k ι ((perm g).toPartialRankEmbedding (⊤ : Class L))) zero_le_one (((is 𝔣 X).copy g).1.mono fun _ => .intro trivial)
      exact ⟨⟨this.1.2 (.inr h.1), (O.copy a b (o h.2)).1.1⟩, this.2.trans (one_mul _)⟩
    times {V W p A X} l f u i j a h le := by
      have H := Fam.of_scales t (scales_pow k ι p.lt.le) p.pos.le ((j.and ((is_const 𝔣 (p.lo.pow ι)).sup ((is 𝔣 X).inf (is_const 𝔣 (p.hi.pow ι)))).1).mono
        fun _ h => ⟨⟨p.indep_lo h.1, p.indep_hi h.1⟩, h.2⟩)
      rw [family_const, family_const, ← layer p A] at H
      have e : (Fibres.times 𝔣 p A X ⊔ Fam.const _ (p.lo.pow ι)) ⊓ Fam.const _ A = Fibres.times 𝔣 p A X := by
        simp only [Fibres.times, family_const, Hom.map_inf] at le ⊢; rw [sup_inf_assoc_of_le] <;> order
      have F := H.1.2 (.inr h.1)
      have F' := e ▸ Class.inf _ F (Fam.fin_const A)
      refine ⟨⟨F', (O.times l f u i j (o a.2) (o h.2) le).1.1⟩, ?_⟩
      simp only [Deg.restrict_d, Fam.toDeg_d, times_bot, family_const, Fam.deg_const, zero_add]
      exact ((deg_le_const F' _).2.antisymm ((deg_le_const F A).1.trans_eq (by rw [e]))).trans H.2
    near {V X r} _ x h := (Fam.exists_deg_le fun f => h ⟨f, x⟩).imp' abs fun K H W p T _ _ j m _ _ => by
      have := H p.lt.le (j.mono fun _ j => ⟨p.indep_lo j, p.indep_hi j⟩) _ (Class.sup _ m.1 (Fam.fin_const (p.lo.pow ι)))
      grw [← layer p (V.amb.pow ι), le_abs_self K, dist_sup_sup, dist_self, add_zero, ← (deg_le_const m.1 _).2] at this
      simp only [Deg.restrict_d, Fam.toDeg_d, times_bot, family_const, Fam.deg_const, zero_add]; exact this
    tr {V D y X} f g h := by
      have H := Fam.of_scales t (scales_rank_one k ι (V.tr y D)) zero_le_one ((h.and (is_tr h y D).1).mono fun _ h => ⟨V.moving_of_subsheaf h.1.1, h.2⟩)
      exact ⟨and_congr (H.1.trans (by simp)) (iff_of_true ((O.tr f g h).1.2 (o h)).1 h), fun _ => H.2.trans (one_mul _)⟩
    inf_const _ h := by rw [family_const]; exact (deg_le_const h.1 _).1
    axis {V F w X r} n _ h i lt := by
      obtain ⟨D, S, big, pos, l⟩ := Fam.exists_cut_lt fun f => lt ⟨f, sh_sec n h i⟩
      refine ⟨D.degree, fun {G T} m j f le => Fibres.general 𝔣 ?_⟩
      have E {F} (n : V.New F w) i := rk_cut_sec (t := t) (isBasis_sec D) pos big n.lt.le ((h.and i).mono fun _ h => ⟨V.alg_of_moving h.1.1, h.2⟩) (is_sec h i w)
      have a := (Fam.deg_le_cut f.1 (isBasis_sec D) S).trans (rk_mono (b := Curve.cut _ S fun z => Fam.shift t z _)
        (Finset.inf_mono_fun fun z _ => scalarComap_mono _ ((Fam.shift t z).mono le)))
      filter_upwards [E n i, E m j, (is_sec h i w).rk, (is_sec h j w).rk, h, i, j] with p e e' r r' h i j
      have := F.width_pos; have := G.width_pos
      rw [r] at l; rw [r', Deg.restrict_d, Fam.toDeg_d]
      linear_combination G.width * a + F.width * l + e' - e + (D.degree : ℝ) * (F.rk_Γ_T ⟨V.alg_of_moving h.1, i⟩ n.lt.le - G.rk_Γ_T ⟨V.alg_of_moving h.1, j⟩ m.lt.le)
    pole {V F w X U b} n m z h l oU oB i oF f := by
      have i' := on_inf i (all_const (Class.pow _ oF))
      have I := (is_sec (moving_inf_pole h l oB) i' (w + b.order)).congr (((is 𝔣 X).inf (is_const 𝔣 (b.B.pow ι))).1.mono fun _ => congrArg (F.Γ · ⊓ _))
      have off : All 𝔣 (F.Off ·) X := (h.and i).mono fun _ h => ⟨V.alg_of_moving h.1.1, h.2⟩
      have off' := off.mono fun _ h => Class.inf _ h (Class.pow F.Off ⟨b.alg, oF⟩)
      have half {κ : Type} [Finite κ] {A : L.Sub κ} (h : (Bdl ⊓ On U) A) {x y : ℝ} (e : F.width * x = h0 ⊥ A w) (e' : F.width * y = h0 ⊥ (A ⊓ b.B.pow κ) (w + b.order)) :
          y = 2⁻¹ * x := mul_left_cancel₀ F.width_pos.ne' <| by
        have := b.h0_of_adds (adds_pow_sub (isSubbundlePair_bot h.1) b.bdl (On.indep_compl (Class.prod _ (Class.bot _) h.2) oB)) (w + b.order)
        rw [bot_inf_eq, add_sub_cancel_right] at this; linarith
      have r : rk (Fibres.sec 𝔣 F (w + b.order) (X ⊓ Fibres.const 𝔣 (b.B.pow ι))) = 2⁻¹ * rk (Fibres.sec 𝔣 F w X) := Fibres.general 𝔣 <| by
        filter_upwards [I.rk, (is_sec h i w).rk, off, off', h, oU] with _ r r' a a' h o
        exact half ⟨h.2.1, o⟩ (r' ▸ F.rk_Γ_T a n.lt.le) (r ▸ F.rk_Γ_T a' m.lt.le)
      have E (D : M k →₀ ℤ) (S : Finset (M k)) big pos : rk (Fam.cut t (secBasis D) S (Fibres.sec 𝔣 F (w + b.order) (X ⊓ Fibres.const 𝔣 (b.B.pow ι)))) =
          2⁻¹ * rk (Fam.cut t (secBasis D) S (Fibres.sec 𝔣 F w X)) := Fibres.general 𝔣 <|
        ((rk_cut_sec (t := t) (S := S) (isBasis_sec D) pos big n.lt.le off (is_sec h i w)).and <|
        (rk_cut_sec (t := t) (isBasis_sec D) pos big m.lt.le off' I).and <| S.eventually_all.2 fun z _ =>
          (Morphism.general (by fun_prop) (move_surjective t z)).eventually (h.and oU)).mono fun _ ⟨e, e', h⟩ =>
            half (Class.finsetInf _ fun z m => ⟨Class.kcomap _ (h z m).1.2.1, Class.kcomap _ (h z m).2⟩) e (by rwa [cut_inf, cut_pow (isBasis_sec D) pos big] at e')
      have f : Fam.Fin t (Fibres.sec 𝔣 F w X) := by
        convert Class.inf _ f.1 (Fam.fin_const ((F.T w).pow ι)) using 1
        simp only [Fibres.sec, family_const, inf_assoc, ← Hom.map_inf, ← pow_inf, inf_eq_right.2 (F.T_mono (le_add_of_nonneg_right z))]
      obtain ⟨f', a⟩ := deg_of_cuts (by norm_num) r f E
      have a' := (deg_of_cuts two_pos (Y' := Fibres.sec 𝔣 F w X) (by linarith) f' fun D S x y => by linarith [E D S x y]).2
      exact ⟨⟨f', sh_sec m (moving_inf_pole h l oB) i'⟩, a'.antisymm (by linarith)⟩ }

theorem Direction.untwisted_vector : (Direction.vector k ι c t V.axes).Untwisted V := fun x D d => ⟨0, by
  filter_upwards [eventually_gt_atTop (-V.ν D)] with a z
  obtain ⟨S, M⟩ := exists_moving d (show Fibres.Fin 𝔣 V x _ from Fibres.finite_const_ambient_pow)
  obtain ⟨F, o, n⟩ := M.exists_axis (a + V.ν D)
  have n := n (by linarith) le_rfl
  have I := ((is_const 𝔣 _).ev (.of_forall fun _ => Class.pow (κ := ι) _ V.subsheaf_ambient) D).sec (((is_const 𝔣 _).of_all (M.ready o)).mono fun _ => And.right) (a + V.ν D)
  rw [q, (degree_eq (s := V.axes) (V := d.fits.wide) le_rfl n (moving_ev d M.left) (M.off_ev o) (finite_of_bounded le_rfl d (bounded _ V) M.left _ n (M.off_ev o))).2,
    I.eq (is_const 𝔣 _) (.of_forall fun _ => rfl)]
  simp only [vector_D_d, family_const, Fam.deg_const]; simp⟩

end GaussianFoundations.Points.Construction.Peel
