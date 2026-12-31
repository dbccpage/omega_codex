import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Frames

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
open PowerSeries (X C coeff)
open scoped PowerSeries

variable {F R R' σ : Type} [VField F] [NRing R] [NRing R'] {c : Const F →ᵣ R} {c' : Const F →ᵣ R'} {γ : Type*} [MulAction 𝔖 γ] {z : γ} {m n : ℕ}
  (T : SeriesSpace F) {a : 𝒪 F} {u u' : Pair F} {f : (𝒪 F)⟦X⟧} {K : RIdeal (𝒪 F)⟦X⟧} {i j : Fin n}

namespace DiscSeries

theorem mem_of_apart {P : Subring (Pair F)} (h : ∀ i a, a ⫫ z → ConfigurationRing.var F i a ∈ P) (k : u ⫫ z) : u ∈ P := by
  have m : u ∈ Subring.closure {b | ∃ i a, ConfigurationRing.var F i a = b} := RTensor.mem (c := fun _ : Fin 2 => 𝒪.ofConst F)
    (Q := Subring.closure {b | ∃ i a, ConfigurationRing.var F i a = b}) (fun a => Subring.subset_closure ⟨0, _, (ConfigurationRing.var F 0).const a⟩)
    (fun i a => Subring.subset_closure ⟨i, a, rfl⟩) u
  refine Subring.closure_le.2 ?_ (Act.mem_closure_apart (by rintro g _ ⟨i, a, rfl⟩; exact ⟨i, g • a, by simp⟩) m k)
  rintro _ ⟨⟨i, a, rfl⟩, k⟩
  obtain ⟨b, e, l⟩ := (ConfigurationRing.var F i).hom.exists_preimage_apart k
  exact e ▸ h i b l

theorem subst_congr {τ A B : Type} [Ring A] [Ring B] {φ : A →ₙ+* MvPowerSeries τ R} {ψ : B →ₙ+* MvPowerSeries τ R} (e : σ ↪ τ) {f : MvPowerSeries σ A}
    {g : MvPowerSeries σ B} (h : ∀ n, φ (f.coeff n) = ψ (g.coeff n)) : Series.subst φ e f = Series.subst ψ e g := by ext; simp only [Series.coeff_subst, h]

theorem arg_var : T.arg (.var j : Arg n c) a = Series.inVar j (c.series ((T.perm j • T.act) a)) := by simp [SeriesSpace.arg, SeriesSpace.actOver]
theorem lies_act (j) : Lies (range (T.frames j)) (T.perm j • T.act) := T.lies_perm (T.lies_frames_zero T.lies) j
theorem subst_apply (y : Arg n c) : T.subst i y f = (T.arg y).subst (.punit i) (T.perm i • f) := rfl
theorem rename_apply (d : Fin m ↪ Fin n) (z : MvPowerSeries _ R) : T.rename d z = Series.rename d (T.shuffle d • z) := rfl
theorem spread_apply (d : Fin m ↪ Fin n) (y : Arg n c) (z) : T.spread d y z = (T.arg y).subst d (T.shuffle d • z) := rfl

theorem shuffle_arg (d : Fin m ↪ Fin n) (j) : T.shuffle d • T.arg (.var j : Arg m c) a = Series.inVar j (c.series ((T.perm (d j) • T.act) (T.shuffle d • a))) := by
  rw [← T.shuffle_perm (T.apart_others_of_lies (T.lies_frames_zero T.lies)), Act.smul_apply_smul, arg_var]; simp

theorem map_subst (Ψ : MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin m) R') {j} (x : Ψ (.X i) = .X j) {y : Arg n c} {w : Arg m c'}
    (h : ∀ k, Ψ (T.arg y (T.perm i • MvPowerSeries.coeff k f)) = T.arg w (T.perm j • MvPowerSeries.coeff k f)) : Ψ (T.subst i y f) = T.subst j w f := by
  have := Series.hom_ext (Ψ.toNonUnitalRingHom.comp (Series.subst (σ := Unit) (T.arg y).toNonUnitalRingHom (.punit i)))
    (Series.subst (σ := Unit) (Ψ.toNonUnitalRingHom.comp (T.arg y).toNonUnitalRingHom) (.punit j)) (by simp)
    (fun _ => by simp only [NonUnitalRingHom.comp_apply, Series.subst_X, map_mul]; exact congrArg _ x) (by simp) (T.perm i • f)
  rw [subst_apply, subst_apply, Act.subst_apply, Act.subst_apply]
  refine this.trans (subst_congr _ fun k => ?_)
  rw [Series.coeff_copy, Series.coeff_copy]; exact h k

theorem push_ideal {H : Type} [FunLike H (MvPowerSeries (Fin n) R) (MvPowerSeries (Fin m) R')] [RingHomClass H _ _] (Ψ : H) {j} {y : Arg n c} {w : Arg m c'}
    (h : ∀ f, f ⫫ T.others → Ψ (T.subst i y f) = T.subst j w f) : RIdeal.push Ψ (T.ideal K i y) = T.ideal K j w := by
  refine eq_of_forall_ge_iff fun J => ?_
  rw [RIdeal.gc Ψ]
  simp only [SeriesSpace.ideal, Submodule.span_le, subset_def, forall_mem_image]
  exact forall₂_congr fun f m => by rw [← h f (T.apart_others_of_lies m.2)]; rfl

end DiscSeries

namespace SeriesSpace
open DiscSeries hiding arg_var

@[simp] theorem arg_pt (x : Point c) : T.arg (.pt x : Arg n c) a = MvPowerSeries.C (x a) := rfl

theorem arg_var : T.arg (.var j : Arg n c) a = Series.inVar j (c.series (T.perm j • T.act (T.perm j • a))) := by
  rw [DiscSeries.arg_var, Act.smul_apply, perm_inv]

theorem arg_const {y : Arg n c} {a : Const F} (h : ∀ j, y = .var j → a ⫫ T.frames j) : T.arg y (𝒪.ofConst F a) = MvPowerSeries.C (c a) := by
  obtain j | x := y
  · rw [arg_var, ← map_smul (𝒪.ofConst F), T.const (T.apart_frame_of_zero (by rw [← smul_apart_smul (g := T.perm j), perm_perm, perm_frames]; exact h j rfl))]; simp
  · simp

theorem arg_apart [Nominal γ] {y : Arg n c} (h : ∀ j, y = .var j → T.frames j ⫫ z) : T.arg y ⫫ z := by
  obtain j | x := y
  exacts [Act.comp_apart NHom.toAct_apart ((T.lies_perm (T.lies_frames_zero (T.lies_actOver c)) j).of_frame (h j rfl).symm).symm, NHom.toAct_apart]

@[simp] theorem subst_one (y : Arg n c) : T.subst i y 1 = 1 := by simp [subst_apply]
@[simp] theorem subst_X (y : Arg n c) : T.subst i y X = MvPowerSeries.X i := by simp [subst_apply]; rfl
theorem subst_C (y : Arg n c) : T.subst i y (C a) = T.arg y (T.perm i • a) := by simp [subst_apply]
theorem subst_fresh (h : a ⫫ T.frames) (y : Arg n c) : T.subst i y (C a) = T.arg y a := by rw [subst_C, T.perm_fresh h]
theorem subst_pt (x : Point c) : T.subst i (.pt x) f = Series.inVar i (x.hom.series (T.perm i • f)) := by
  rw [subst_apply, Act.subst_apply]; exact subst_congr (ψ := MvPowerSeries.C.toNonUnitalRingHom) (g := x.hom.series (T.perm i • f)) _ fun _ => rfl

theorem _root_.QuaternionForms.DiscSeries.bind_const {y : Arg n c} (e : σ ↪ Fin n) {φ : MvPowerSeries σ (Const F)} (h : ∀ j, y = .var j → φ ⫫ T.frames j) :
    (T.arg y).subst e ((𝒪.ofConst F).series φ) = Series.rename e (c.series φ) :=
  subst_congr _ fun _ => T.arg_const fun j e => Series.coeff_apart (h j e)

theorem subst_const {y : Arg n c} (o : y ≠ .var i) {φ : (Const F)⟦X⟧} (h : φ ⫫ T.others) :
    T.subst i y ((𝒪.ofConst F).series φ) = Series.inVar i (c.series (T.perm i • φ)) := by
  rw [subst_apply, ← map_smul]; exact bind_const T _ fun j e => T.perm_apart h (by grind)

theorem subst_actOver {y : Arg n c} (o : y ≠ .var i) (h : a ⫫ T.frames) : T.subst i y (T.actOver (𝒪.ofConst F) a) = T.arg (.var i : Arg n c) a := by
  rw [actOver_apply, T.subst_const o (Act.apply_apart (T.apart_others_of_lies (T.lies_frames_zero T.lies)) (T.apart_others h)), arg_var, T.perm_fresh h]

theorem subst_apart [Nominal γ] {y : Arg n c} (h : ∀ j, y = .var j → T.frames j ⫫ z) (k : T.perm i • f ⫫ z) : T.subst i y f ⫫ z :=
  Act.apply_apart (Act.subst_apart _ _ (T.arg_apart h)) k

instance unital_arg₂ (y w : Arg n c) : (T.arg₂ y w).Unital := ⟨by unfold arg₂; split <;> (try split) <;> simp [Act.smul_apply]⟩
@[simp] theorem arg₂_pt (x x' : Point c) : T.arg₂ (.pt x : Arg n c) (.pt x') u = MvPowerSeries.C (x.pair x' u) := rfl

theorem subst_pair {y : Arg n c} (o : y ≠ .var i) (h : u ⫫ T.frames) : T.subst i y (T.pair u) = T.arg₂ (.var i) y u := by
  simp [arg₂, o, Act.smul_apply, T.perm_fresh h, subst_apply]

theorem _root_.QuaternionForms.DiscSeries.arg₂_var (y w : Arg n c) (h : a ⫫ T.frames) :
    T.arg₂ y w (ConfigurationRing.var F 0 a) = T.arg y a ∧ T.arg₂ y w (ConfigurationRing.var F 1 a) = T.arg w a := by
  have k (i) {w : Arg n c} (o : w ≠ .var i) : T.arg₂ (.var i) w (ConfigurationRing.var F 0 a) = T.arg (.var i : Arg n c) a ∧ T.arg₂ (.var i) w (ConfigurationRing.var F 1 a) = T.arg w a := by
    simp [← T.subst_pair o (NHom.apart _ h), T.pair_fst (T.apart_frames h 0), T.pair_snd (T.apart_frames h 0), T.subst_actOver o h, T.subst_fresh h]
  obtain i | x := y
  · obtain rfl | o := eq_or_ne w (.var i)
    exacts [by simp [arg₂], k i o]
  obtain j | x' := w
  exacts [by simpa [arg₂] using (k j (w := .pt x) (by simp)).symm, by simp]

theorem arg₂_fst (y w : Arg n c) (h : a ⫫ T.frames) : T.arg₂ y w (ConfigurationRing.var F 0 a) = T.arg y a := (arg₂_var T y w h).1
theorem arg₂_snd (y w : Arg n c) (h : a ⫫ T.frames) : T.arg₂ y w (ConfigurationRing.var F 1 a) = T.arg w a := (arg₂_var T y w h).2

theorem arg₂_swap (y w : Arg n c) (h : u ⫫ T.frames) : T.arg₂ y w ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) u) = T.arg₂ w y u :=
  ConfigurationRing.eq_of_apart ((T.arg₂ y w).comp ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0)).toAct) (T.arg₂ w y) (by simp +contextual [arg₂_fst, arg₂_snd]) h

theorem arg₂_apart [Nominal γ] {y w : Arg n c} (h : ∀ j, y = .var j ∨ w = .var j → T.frames j ⫫ z) : T.arg₂ y w ⫫ z := by
  have k (j) (e) : T.perm (j : Fin n) • T.pair ⫫ z := ((T.lies_perm T.lies_pair j).of_frame (h j e).symm).symm
  have := T.arg_apart fun j e => h j (.inl e)
  have := T.arg_apart fun j e => h j (.inr e)
  unfold arg₂; split
  · apart
  · have := k _ (.inr rfl); apart
  · have := k _ (.inl rfl); split
    exacts [Act.comp_apart ‹_› NHom.toAct_apart, by apart]

theorem _root_.QuaternionForms.DiscSeries.arg₂_mem {y w : Arg n c} {P : Subring (MvPowerSeries (Fin n) R)} (h : ∀ (y : Arg n c) a, a ⫫ T.frames → a ⫫ z → T.arg y a ∈ P)
    (k : u ⫫ T.frames) (l : u ⫫ z) : T.arg₂ y w u ∈ P :=
  mem_of_apart (P := P.comap (T.arg₂ y w).toRingHom) (by simp +contextual [arg₂_fst, arg₂_snd, h]) (apart_prod.2 ⟨k, l⟩)

theorem _root_.QuaternionForms.DiscSeries.commute_arg (y w : Arg n c) {b : 𝒪 F} (h : ∀ j, y ≠ w → y = .var j → b ⫫ T.frames j)
    (k : ∀ j, y ≠ w → w = .var j → a ⫫ T.frames j) (l : a ⫫ b) : Commute (T.arg y a) (T.arg w b) := by
  obtain rfl | o := eq_or_ne y w
  · exact l.comm.map _
  have := T.arg_apart fun j e => (h j o e).symm
  have := T.arg_apart fun j e => (k j o e).symm
  have : T.arg y ⫫ T.arg w := T.arg_apart fun i e => (T.arg_apart fun j f => T.frames_apart (by grind)).symm
  exact Apart.comm (by apart)

theorem commute_arg₂ (y w y' w' : Arg n c) (h : u ⫫ T.frames) (k : u' ⫫ T.frames) (l : u ⫫ u') : Commute (T.arg₂ y w u) (T.arg₂ y' w' u') := by
  have e {a b : MvPowerSeries (Fin n) R} : b ∈ Subring.centralizer {a} ↔ Commute a b := by simp [Subring.mem_centralizer_iff, commute_iff_eq]
  exact e.1 (arg₂_mem T (fun y a p q => e.2 (e.1 (arg₂_mem T (fun w b r s =>
    e.2 (commute_arg T _ _ (fun _ _ _ => T.apart_frames r _) (fun _ _ _ => T.apart_frames p _) s.symm)) h q.symm)).symm) k l.symm)

theorem _root_.QuaternionForms.DiscSeries.map_arg₂ (Ψ : MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin m) R') {y w : Arg n c} {y' w' : Arg m c'}
    (h : ∀ a, a ⫫ T.frames → Ψ (T.arg y a) = T.arg y' a ∧ Ψ (T.arg w a) = T.arg w' a) (k : u ⫫ T.frames) : Ψ (T.arg₂ y w u) = T.arg₂ y' w' u :=
  ConfigurationRing.eq_of_apart (Ψ.comp (T.arg₂ y w).toRingHom) (T.arg₂ y' w') (by simp +contextual [arg₂_fst, arg₂_snd, h]) k

section
variable (φ : R →ᵣ R') (q : φ.comp c = c') (y w : Arg n c)

theorem series_arg : φ.series (T.arg y a) = T.arg (y.map φ q) a := by cases y <;> simp [DiscSeries.arg_var, q]

theorem series_arg₂ (h : u ⫫ T.frames) : φ.series (T.arg₂ y w u) = T.arg₂ (y.map φ q) (w.map φ q) u :=
  map_arg₂ T φ.series.toRingHom (fun _ _ => ⟨T.series_arg .., T.series_arg ..⟩) h

theorem series_subst : φ.series (T.subst i y f) = T.subst i (y.map φ q) f := map_subst T φ.series.toRingHom (φ.series_X i) fun _ => T.series_arg ..
theorem series_ideal : RIdeal.push φ.series (T.ideal K i y) = T.ideal K i (y.map φ q) := push_ideal T _ fun _ _ => T.series_subst ..

end

section
variable (d : Fin m ↪ Fin n) (y w : Arg m c) {i : Fin m}

@[simp] theorem rename_X : T.rename d (MvPowerSeries.X i : MvPowerSeries _ R) = MvPowerSeries.X (d i) := by simp [rename_apply]

theorem _root_.QuaternionForms.DiscSeries.rename_any : T.rename d (T.arg y a) = T.arg (y.rename d) (T.shuffle d • a) := by
  cases y
  · rw [rename_apply, shuffle_arg]; simp [DiscSeries.arg_var]
  · simp [rename_apply]

theorem rename_arg (h : a ⫫ T.frames) : T.rename d (T.arg y a) = T.arg (y.rename d) a := by rw [rename_any, T.shuffle_fresh h]

theorem rename_arg₂ (h : u ⫫ T.frames) : T.rename d (T.arg₂ y w u) = T.arg₂ (y.rename d) (w.rename d) u :=
  map_arg₂ T _ (fun _ h => ⟨T.rename_arg d y h, T.rename_arg d w h⟩) h

theorem rename_subst (h : f ⫫ T.others) : T.rename d (T.subst i y f) = T.subst (d i) (y.rename d) f :=
  map_subst T _ (T.rename_X d) fun _ => by rw [rename_any, T.shuffle_perm (Series.coeff_apart h)]

theorem rename_ideal : RIdeal.push (T.rename d) (T.ideal K i y) = T.ideal K (d i) (y.rename d) := push_ideal T _ fun _ => T.rename_subst d y

end

section
variable (d : Fin m ↪ Fin n) {x : Arg n c} {y w : Arg m (𝒪.ofConst F)} {i : Fin m}

@[simp] theorem spread_X : T.spread d x (MvPowerSeries.X i) = MvPowerSeries.X (d i) := by simp [spread_apply]

theorem series_spread (φ : R →ᵣ R') (q : φ.comp c = c') (z) : φ.series (T.spread d x z) = T.spread d (x.map φ q) z :=
  Series.hom_ext (φ.series.toRingHom.comp (T.spread d x)) (T.spread d (x.map φ q)) (by simp [spread_apply, T.series_arg φ q, -Arg.map]) (by simp) (by simp) z

theorem _root_.QuaternionForms.DiscSeries.spread_any (o : ∀ j, x ≠ .var (d j)) (p : y.Plain) (h : ∀ l, x = .var l → T.shuffle d • a ⫫ T.frames l) :
    T.spread d x (T.arg y a) = T.arg (.spread d x y) (T.shuffle d • a) := by
  obtain j | y := y
  · rw [spread_apply, shuffle_arg, ← NHom.series_inVar, bind_const T]
    · simp [DiscSeries.arg_var]
    exact fun l e => Series.inVar_apart (Act.apply_apart ((lies_act T _).of_frame (T.frames_apart (by have := o j; grind))).symm (h l e))
  · cases p; simp [spread_apply]

theorem spread_arg (o : ∀ j, x ≠ .var (d j)) (p : y.Plain) (h : a ⫫ T.frames) : T.spread d x (T.arg y a) = T.arg (.spread d x y) a := by
  rw [spread_any T d o p] <;> simp only [T.shuffle_fresh h, T.apart_frames h, implies_true]

theorem spread_arg₂ (o : ∀ j, x ≠ .var (d j)) (p : y.Plain) (q : w.Plain) (h : u ⫫ T.frames) :
    T.spread d x (T.arg₂ y w u) = T.arg₂ (.spread d x y) (.spread d x w) u :=
  map_arg₂ T _ (fun _ h => ⟨T.spread_arg d o p h, T.spread_arg d o q h⟩) h

theorem spread_subst (o : ∀ j, x ≠ .var (d j)) (p : y.Plain) (h : f ⫫ T.others) : T.spread d x (T.subst i y f) = T.subst (d i) (.spread d x y) f :=
  map_subst T _ (T.spread_X d) fun _ => by
    rw [spread_any T d o p] <;> rw [T.shuffle_perm (Series.coeff_apart h)]
    exact fun l e => T.perm_apart (Series.coeff_apart h) (by have := o i; grind)

theorem spread_ideal (o : ∀ j, x ≠ .var (d j)) (p : y.Plain) : RIdeal.push (T.spread d x) (T.ideal K i y) = T.ideal K (d i) (.spread d x y) :=
  push_ideal T _ fun _ => T.spread_subst d o p

end

theorem _root_.QuaternionForms.DiscSeries.ideal_img (l : Lies (range (T.frames 0)) f) (y : Arg n c) : T.ideal (img f) i y = img (T.subst i y f) :=
  le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ m => mem_img.2 (map_dvd _ (mem_img.1 m.1))))
    (img_le.2 (Submodule.subset_span ⟨f, ⟨self_mem_img f, l⟩, rfl⟩))

@[gcongr] theorem ideal_mono {K K' : RIdeal (𝒪 F)⟦X⟧} (h : K ≤ K') (i : Fin n) (y : Arg n c) : T.ideal K i y ≤ T.ideal K' i y :=
  Submodule.span_mono (image_mono fun _ m => ⟨h m.1, m.2⟩)

@[simp] theorem ideal_top (i : Fin n) (y : Arg n c) : T.ideal ⊤ i y = ⊤ := RIdeal.eq_top_iff.2 (Submodule.subset_span ⟨1, by simp, by simp⟩)

end SeriesSpace
end QuaternionForms
