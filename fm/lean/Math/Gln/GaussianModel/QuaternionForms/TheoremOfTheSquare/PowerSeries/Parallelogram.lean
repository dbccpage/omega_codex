import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.PowerSeries.RegularSequence
import Gln.GaussianModel.QuaternionForms.Disc.Kernel.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.Equation.Theorems
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms.Square
open GaussianFoundations.Laurent PowerSeries Set

variable {F : Type} [VField F] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {y : γ}

inductive Edge | x | z | u | v

instance : Finite Edge := .of_surjective ![Edge.x, .z, .u, .v] fun | .x => ⟨0, rfl⟩ | .z => ⟨1, rfl⟩ | .u => ⟨2, rfl⟩ | .v => ⟨3, rfl⟩

def Edge.fst : Edge → Fin 3 | x => 0 | z => 1 | _ => 2

def Edge.snd : Edge → Option (Fin 3) | u => some 1 | v => some 0 | _ => none

theorem mem_of_apart {a : Pair F} (h : a ⫫ y) {Q : Subring (Pair F)} (k : ∀ i b, b ⫫ y → ConfigurationRing.var F i b ∈ Q) : a ∈ Q := by
  obtain ⟨f, l⟩ := exists_frame y
  obtain ⟨g, e⟩ := exists_fresh_eq f 0 a
  obtain ⟨g', p, q⟩ := h.exists_glue (g := g) (h := 1) (by rw [← e, one_smul]; exact l.of_frame (fresh_apart ..))
  have (i) (b) : g'⁻¹ • fresh f 0 (ConfigurationRing.var F (ι := Fin 2) i b) ∈ Q := by
    simpa using k i (g'⁻¹ • fresh f 0 b) (by rw [← smul_apart_smul (g := g'), q]; simpa using l.of_frame (fresh_apart ..))
  have : g'⁻¹ • fresh f 0 a ∈ Q := RTensor.mem (Q := Q.comap ((MulSemiringAction.toRingHom 𝔖 _ g'⁻¹).comp (freshHom f 0)))
    (fun c => RTensor.inj_base (fun _ : Fin 2 => 𝒪.ofConst F) 0 c ▸ this 0 _) this a
  rwa [e, ← p, inv_smul_smul] at this

variable (F) in
def inVar : Fin 3 → (𝒪 F)⟦X⟧ →ᵣ Three F := ![(Series.constHom _ _).comp (Series.constHom _ _),
  (Series.constHom _ _).comp (up (.id (𝒪 F))).series, (up (up (.id (𝒪 F)))).series]

variable (T : SeriesSpace F) {a b : 𝒪 F} {f f' : Pair F} {i : ℕ} {e : Edge}

def act (i : ℕ) : Act (𝒪 F) (𝒪 F)⟦X⟧ := T.perm i • T.actOver (𝒪.ofConst F)

def pair (i : ℕ) : Act (Pair F) (𝒪 F)⟦X⟧ := T.perm i • T.pair

instance : (act T i).Unital := ⟨by simp [act, Act.smul_apply]⟩
instance : (pair T i).Unital := ⟨by simp [pair, Act.smul_apply]⟩

def val : Option (Fin 3) → Act (𝒪 F) (Three F)
  | none => (up (up (up (.id (𝒪 F))))).toAct
  | some i => (inVar F i).toAct.comp (act T i)

def side : Edge → (𝒪 F)⟦X⟧ →+* Three F
  | .x => (inVar F 0).toRingHom
  | .z => (inVar F 1).toRingHom
  | .u => map ((map C).comp (act T 1).toRingHom)
  | .v => map (C.comp (act T 0).toRingHom)

def ev (e : Edge) : Pair F →+* Three F := (side T e).comp (pair T e.fst).toRingHom

variable {T}

omit [Nominal γ] in
theorem perm_apart (h : y ⫫ T.frames i) : (T.perm i)⁻¹ • y ⫫ T.frames 0 := by rw [← smul_apart_smul (g := T.perm i)]; simpa

omit [Nominal γ] in
theorem act_apart (h : T.frames i ⫫ y) : act T i ⫫ y := by
  have := T.act_apart (T.frames_zero_fst ▸ Frame.fst_apart (perm_apart h.symm).symm)
  rw [act, ← smul_inv_smul (T.perm i) y, smul_apart_smul, SeriesSpace.actOver]; exact this.of (by simp +contextual)

omit [Nominal γ] in
theorem pair_apart (h : T.frames i ⫫ y) : pair T i ⫫ y := by simpa using! (T.lies_pair.of_frame (perm_apart h.symm)).symm.smul (T.perm i)

theorem act_const {c : Const F} (h : c ⫫ T.frames i) : act T i (𝒪.ofConst F c) = C (𝒪.ofConst F c) := by
  rw [act, Act.smul_apply, ← map_smul (𝒪.ofConst F), T.actOver_apply, T.const (T.frames_zero_fst ▸ Frame.apart_fst (perm_apart h))]; simp

theorem side_C (e a) : side T e (C a) = val T e.snd a := by cases e <;> simp [side, val, Edge.snd, inVar] <;> rfl

theorem ev_snd (h : a ⫫ T.frames) : ev T e (ConfigurationRing.var F 1 a) = val T e.snd a := by
  rw [← side_C]; refine congrArg (side T e) ?_
  rw [Act.coe_toRingHom, pair, Act.smul_apply, ← map_smul (ConfigurationRing.var F _).hom, T.pair_snd (perm_apart (h.symm.apply _).symm)]; simp

theorem ev_fst (h : a ⫫ T.frames) : ev T e (ConfigurationRing.var F 0 a) = val T e.fst a := by
  have k (i) : a ⫫ T.frames i := (h.symm.apply _).symm
  have this (i : ℕ) : pair T i (ConfigurationRing.var F 0 a) = act T i a := by rw [pair, Act.smul_apply, ← map_smul (ConfigurationRing.var F _).hom, T.pair_fst (perm_apart (k i))]; rfl
  have c (i n) (o : i ≠ 2) : act T i (coeff n (act T 2 a)) = C (coeff n (act T 2 a)) := by
    obtain ⟨c, e⟩ : ∃ c, coeff n (act T 2 a) = 𝒪.ofConst F c :=
      ⟨T.perm 2 • coeff n (T.act ((T.perm 2)⁻¹ • a)), by simp [act, Act.smul_apply, T.actOver_apply]⟩
    have p := Series.coeff_apart₁ (n := n) (Act.apply_apart (act_apart (T.frames_apart o.symm)) (k i))
    rw [e] at p ⊢; exact act_const (Const.coe_apart_iff.1 (𝒪.coe_apart p))
  change side T e (pair T _ _) = inVar F e.fst (act T e.fst a); rw [this]
  cases e
  iterate 2 rfl
  all_goals refine PowerSeries.ext fun n => ?_; simp [side, inVar, Edge.fst, c]

theorem val_apart {i} (h : ∀ k : Fin 3, i = some k → T.frames k ⫫ y) : val T i ⫫ y := by
  cases i; exacts [NHom.toAct_apart, Act.comp_apart NHom.toAct_apart (act_apart (h _ rfl))]

theorem ev_mem {Q : Subring (Three F)} (h : f ⫫ y) (p : f ⫫ T.frames) (c : ∀ i a, a ⫫ y → a ⫫ T.frames → val T i a ∈ Q) : ev T e f ∈ Q := by
  refine mem_of_apart (Q := Q.comap (ev T e)) (apart_prod.2 ⟨h, p⟩) fun i b o => Subring.mem_comap.2 ?_
  obtain ⟨o, o'⟩ := apart_prod.1 o
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [ev_fst o' ▸ c _ b o o', ev_snd o' ▸ c _ b o o']

theorem ev_apart (h : f ⫫ y) (p : f ⫫ T.frames) (q : T.frames ⫫ y) : ev T e f ⫫ y :=
  ev_mem (Q := apartFrom _ y) h p fun _ _ o _ => Act.apply_apart (val_apart fun _ _ => q.apply _) o

theorem commute_val (h : a ⫫ b) (p : a ⫫ T.frames) (q : b ⫫ T.frames) (i j) : Commute (val T i a) (val T j b) := by
  obtain rfl | n := eq_or_ne i j
  · exact h.comm.map _
  have : val T i ⫫ b := val_apart fun _ _ => q.symm.apply _
  have : val T j ⫫ a := val_apart fun _ _ => p.symm.apply _
  have : val T i ⫫ val T j := val_apart fun _ _ => .symm (val_apart fun _ _ => T.frames_apart (by grind))
  exact Apart.comm (by apart)

theorem commute_ev (h : f ⫫ f') (p : f ⫫ T.frames) (q : f' ⫫ T.frames) (e e') : Commute (ev T e f) (ev T e' f') :=
  .symm <| ev_mem (Q := .centralizer {_}) h p (fun i _ o p => forall_eq.2 <|
    ev_mem (Q := .centralizer {_}) o.symm q (fun j _ o q => forall_eq.2 (commute_val o.symm p q i j)) _ rfl |>.symm) _ rfl

variable (T) in
def ker (e : Edge) (K : RIdeal (𝒪 F)⟦X⟧) : RIdeal (Three F) := RIdeal.push (side T e) (T.perm e.fst • K)

theorem exists_transfer {ι : Type} [Finite ι] (f : ι → Pair F) (h : ∀ i, f i ⫫ T.frames) (e) : ∃ Φ : (𝒪 F)⟦X⟧ →+* Three F,
    (∀ i, ev T e (f i) = Φ (T.pair (f i))) ∧ ∀ K, T.IsKernel K → ker T e K = RIdeal.push Φ K := by
  obtain ⟨g, p, q⟩ := ((pi_apart.2 h).symm.apply 0).exists_glue (g := T.perm e.fst) (h := 1) (by simpa using (pi_apart.2 h).symm.apply _)
  have o {δ : Type} [MulAction 𝔖 δ] {y : δ} (l : Lies (range (T.frames 0)) y) : T.perm e.fst • y = g • y :=
    l.congr (forall_mem_range.2 fun n => congrArg (· n) p.symm)
  refine ⟨(side T e).comp (MulSemiringAction.toRingHom 𝔖 _ g), fun i => congrArg (side T e) ?_, fun K k => ?_⟩
  · rw [Act.coe_toRingHom, pair, o T.lies_pair]; nth_rw 1 [← show g • f i = f i by simpa using congrFun q i]; exact Act.smul_apply_smul
  · rw [ker, o (k.lies.mono (T.frames_zero_fst ▸ range_comp_subset_range (2 * ·) _)), RIdeal.copy_eq_push]; exact RIdeal.push_push _ _ _ fun _ => rfl

theorem exists_equiv (A : Type) [Ring A] : ∃ θ : A⟦X⟧⟦X⟧⟦X⟧ ≃+* MvPowerSeries (Fin 3) A,
    (∀ a, θ (C (C (C a))) = MvPowerSeries.C a) ∧ θ (C (C X)) = .X 0 ∧ θ (C X) = .X 1 ∧ θ X = .X 2 := by
  let e : (Unit ⊕ Unit) ⊕ Unit ≃ Fin 3 := .ofBijective (Sum.elim (Sum.elim 2 1) 0) (by decide)
  obtain ⟨θ, h⟩ : ∃ θ : MvPowerSeries _ A ≃+* _, ∀ f, θ f = Series.rename e.toEmbedding f := ⟨.ofBijective (Series.rename e.toEmbedding)
    ⟨Series.rename_injective _, fun f => ⟨Series.rename e.symm.toEmbedding f, by simp⟩⟩, fun _ => rfl⟩
  exact ⟨Series.curry.symm.trans (Series.curry.symm.trans θ), by simp [PowerSeries.C, PowerSeries.X, e, h]⟩

variable {D : Type} [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} (Δ : PreDisc S) {B C P Q P' : Profile D}

set_option maxHeartbeats 800000 in
theorem ker_le (h : B.Fits C Q) (k : Q.Fits P' P) :
    ker Δ.1 .u (Δ.K P) ≤ ker Δ.1 .v (Δ.K B) ⊔ ker Δ.1 .x (Δ.K C) ⊔ ker Δ.1 .z (Δ.K P'.adj) ∧
    ker Δ.1 .v (Δ.K P) ≤ ker Δ.1 .u (Δ.K B) ⊔ ker Δ.1 .z (Δ.K C) ⊔ ker Δ.1 .x (Δ.K P'.adj) := by
  obtain ⟨θ, c, x₀, x₁, x₂⟩ := exists_equiv (𝒪 F)
  have iC (i a) : inVar F i (.C a) = .C (.C (.C a)) := by fin_cases i <;> simp [inVar] <;> rfl
  have iX (i) : θ (inVar F i X) = .X i := by fin_cases i <;> simpa [inVar]
  have iV (i f) : θ (inVar F i f) = Series.inVar i f := Series.hom_ext (θ.toRingHom.comp (inVar F i).toRingHom) (Series.inVar i)
    (fun a => ((congrArg θ (iC i a)).trans (c a)).trans (Series.inVar_C i).symm) (fun _ => (iX i).trans (Series.inVar_X i).symm)
    (fun _ => by simp [Series.inVar]) f
  have this (e : Edge) (P) : ker Δ.1 e (Δ.K P) = RIdeal.push θ.symm (Δ.𝒦 e.fst P (e.snd.elim (.pt (.id F)) .var)) := by
    obtain ⟨f, _, _, _, l, o, -⟩ := (Δ.isKernel P).exists_division
    rw [PreDisc.𝒦, SeriesSpace.IsKernel.ideal_eq o (lies_prod.1 l).1, ker, ← o, RIdeal.copy_img, RIdeal.push_img, RIdeal.push_img]
    suffices h : ∀ f, θ.toRingHom.comp (side Δ.1 e) f = (Δ.arg (e.snd.elim (.pt (.id F)) .var)).subst (.punit e.fst) f by
      rw [SeriesSpace.subst, NonUnitalRingHom.comp_apply, Act.coe_toNonUnitalRingHom, ← h]; exact congrArg img (θ.symm_apply_apply _).symm
    refine Series.hom_ext _ _ (fun a => ?_) (fun _ => ?_) (by simp)
    · rw [Act.subst_C]; refine (congrArg θ (side_C e a)).trans ?_; cases e.snd; exacts [c a, iV _ _]
    · have : side Δ.1 e X = inVar F e.fst X := by cases e <;> simp [side, inVar, Edge.fst]
      refine ((congrArg θ this).trans (iX _)).trans ?_
      cases e.snd <;> simp [SeriesSpace.arg, Act.smul_apply] <;> rfl
  simp only [this, ← RIdeal.push_sup]
  constructor <;> refine RIdeal.push_mono _ ((Δ.binomial_mid k (by decide) (y := .pt (.id F)) (by simp) (by simp)).trans (sup_le_sup_right ?_ _)) <;>
    exact Δ.binomial h (by decide) (by simp) (by simp)

end QuaternionForms.Square
