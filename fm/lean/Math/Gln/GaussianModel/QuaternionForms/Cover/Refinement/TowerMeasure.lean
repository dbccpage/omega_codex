import Gln.GaussianModel.QuaternionForms.Cover.Refinement.SpectralParts

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open PowerSeries (X C)
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling F D)
  {T : SeriesSpace F} {K K' : RIdeal (𝒪 F)⟦X⟧} {i j : Fin 2}

variable (F) in
@[simp] def args : Option (Fin 2) → Arg 2 (𝒪.ofConst F)
  | some i => .var i
  | none => .pt (.id F)

theorem args_isSubstitutable {o} (h : o ≠ some i) : (args F o).IsSubstitutable₂ i := by cases o <;> simp_all [Point.depth]
theorem args_ne {o} (h : o ≠ some i) : args F o ≠ .var i := by cases o <;> simp_all

theorem exists_triple (T : SeriesSpace F) : ∃ θ : Act (ConfigurationRing F (Option (Fin 2))) (MvPowerSeries (Fin 2) (𝒪 F)), θ.Unital ∧
    ∀ o a, a ⫫ (θ, T.frames) → θ (ConfigurationRing.var F o a) = T.arg (args F o) a := by
  obtain ⟨θ, -, u, -, h⟩ := RTensor.exists_act (z := ()) (fun _ => 𝒪.ofConst F) ((Series.constHom _ _).comp (𝒪.ofConst F)).toAct (fun o => T.arg (args F o))
    (fun _ => Act.agrees_of_apart T.frames fun _ p => T.arg_const fun j _ => T.apart_frames p j)
    (fun o o' _ => Act.commutes_of_apart T.frames fun a b p q r => by
      rw [← T.arg₂_fst _ (.var 0) q, ← T.arg₂_fst _ (.var 0) r]; exact T.commute_arg₂ _ _ _ _ (by apart) (by apart) (by apart)) apart_unit apart_unit
  exact ⟨θ, ⟨u.trans (by simp)⟩, fun o a p => (h o).apply_hom (apart_prod.1 p).1 (T.arg_apart fun j _ => (apart_prod.1 p).2.symm.apply j).symm⟩

def triple (T : SeriesSpace F) := (exists_triple T).choose

instance : (triple T).Unital := (exists_triple T).choose_spec.1
theorem triple_var {a : 𝒪 F} (h : a ⫫ (triple T, T.frames)) (o) : triple T (ConfigurationRing.var F o a) = T.arg (args F o) a := (exists_triple T).choose_spec.2 o a h

variable (T K K' i j) in
def tower (o : Option (Fin 2)) := T.ideal K i (args F o) ⊔ T.ideal K' j (.pt (.id F))

def place (i : Fin 2) (σ τ : D) (o : Option (Fin 2)) : D := if o = some i then σ else o.elim 1 fun _ => τ

def lower (i : Fin 2) (τ : D) : ConfigurationRing F (Option (Fin 2)) →ᵣ Pair F :=
  ConfigurationRing.lift fun o => if o = some i then ConfigurationRing.var F 0 else S.move (o.elim 1 fun _ => τ) (ConfigurationRing.var F 1)

theorem back_apart {γ : Type*} [MulAction 𝔖 γ] {z : γ} {j : ℕ} (h : z ⫫ T.frames j) : T.perm j • z ⫫ T.frames 0 := by
  rwa [← smul_apart_smul (g := T.perm j), T.perm_perm, T.perm_frames]

theorem Basis.lies_b (B : Basis T K) (k) : Lies (range (T.frames 0)) (B.b k) := (lies_prod.1 (lies_prod.1 B.lies).2).2.apply k

def Basis.vec (B : Basis T K) (i : Fin 2) (k : B.κ) : MvPowerSeries (Fin 2) (𝒪 F) := Series.inVar i ((𝒪.ofConst F).series (T.perm i • B.b k))

theorem Basis.lies_vec (B : Basis T K) (k) : Lies (range (T.frames i)) (B.vec i k) := (Series.inVarHom i).lies (NHom.lies _ (T.lies_perm (B.lies_b k) i))

theorem Basis.subst_b (B : Basis T K) {y : Arg 2 (𝒪.ofConst F)} (h : y ≠ .var i) (k) : T.subst i y ((𝒪.ofConst F).series (B.b k)) = B.vec i k :=
  T.subst_const h (T.apart_others_of_lies (B.lies_b k))

theorem Basis.exists_lower (B : Basis T K) (h : T.IsKernel K) (d : i ≠ j) {o} (n : o ≠ some i) {a} (p : a ⫫ (triple T, T.frames)) :
    ∃ u : Pair F, u ⫫ T.frames 0 ∧ Scal (T.ideal K i (args F o)) (B.vec i) (triple T a) (T.subst j (.pt (.id F)) (T.pair u)) ∧
      ∀ τ, Scal (img ((S.int (o.elim 1 fun _ => τ)).series B.f)) (fun k => (𝒪.ofConst F).series (B.b k)) (T.pair (lower S i τ a))
        (C (T.perm i • T.perm j • (S.move τ (.id F)).pair (.id F) u)) := by
  have t {o} (n : o ≠ some i) {r : 𝒪 F} (p : r ⫫ T.frames j) : ∃ u : Pair F, u ⫫ T.frames 0 ∧ T.subst j (.pt (.id F)) (T.pair u) = T.arg (args F o) r ∧
      ∀ τ, T.perm j • (S.move τ (.id F)).pair (.id F) u = S.int (o.elim 1 fun _ => τ) r := by
    have p := back_apart p
    obtain _ | k := o
    · exact ⟨ConfigurationRing.var F 1 _, NHom.apart _ p, by rw [T.pair_snd p, T.subst_C]; simp, by simp⟩
    · obtain rfl : k = j := by grind
      exact ⟨ConfigurationRing.var F 0 _, NHom.apart _ p, by rw [T.pair_fst p, T.subst_pt]; simp [T.arg_var, T.actOver_apply], by simp⟩
  refine configuration_apart_induction p (fun k a p => ?_) (fun _ _ ⟨u, p, h, k⟩ ⟨w, q, l, m⟩ => ⟨u + w, by apart, by simpa using h.add l, fun τ => by simpa using (k τ).add (m τ)⟩)
    fun _ _ ⟨u, p, h, k⟩ ⟨w, q, l, m⟩ => ⟨u * w, by apart, by simpa using h.mul l, fun τ => by simpa using (k τ).mul (m τ)⟩
  rw [triple_var p]
  have p := (apart_prod.1 p).2
  have p₀ := T.apart_frames p 0
  obtain rfl | m := eq_or_ne k (some i)
  · obtain ⟨r, s, q⟩ := B.scal_apart p₀ ((T.apart_others p).prod (T.apart_others_of_lies (Frame.lies _)))
    obtain ⟨u, q, e, f⟩ := t n (T.perm_apart q (Fin.val_injective.ne d))
    refine ⟨u, q, ?_, fun τ => ?_⟩
    · simpa only [e, args.eq_1, T.subst_C, T.subst_actOver (args_ne n) p, B.subst_b (args_ne n), SeriesSpace.IsKernel.ideal_eq B.gen (lies_prod.1 B.lies).1]
        using s.map (T.subst i (args F o))
    · simpa [f, lower, T.pair_fst p₀, T.actOver_apply] using s.map (S.int (o.elim 1 fun _ => τ)).series
  · obtain ⟨u, q, e, f⟩ := t m (T.apart_frames p j)
    refine ⟨u, q, ?_⟩
    rw [e]
    refine ⟨.of_commute (h.arg_mem_stab _ _ (args_ne n) (T.apart_frames p i) fun j _ => T.apart_frames p j) fun l => ?_, fun τ => ?_⟩
    · have c : T.arg (args F k) ⫫ T.frames i := T.arg_apart fun j e => T.frames_apart (Fin.val_injective.ne fun h => args_ne m (e.trans (congrArg _ h)))
      exact ((B.lies_vec (i := i) l).of_frame (Act.apply_apart c (T.apart_frames p i))).comm
    · rw [f, ← map_smul, T.perm_fresh p]
      obtain ⟨f, -, b⟩ := by simpa only [apart_prod] using B.lies.of_frame (Series.C_apart₁ ((S.int (k.elim 1 fun _ => τ)).apart p₀))
      simpa [lower, m, T.pair_snd (NHom.apart _ p₀)] using
        Scal.of_apart ((S.int (o.elim 1 fun _ => τ)).series.apart f.symm).symm fun i => ((𝒪.ofConst F).series.apart (b.symm.apply i)).symm

theorem triple_mem_stab (h : T.IsKernel K) {o} (n : o ≠ some i) {a} (p : a ⫫ (triple T, T.frames)) : triple T a ∈ RIdeal.stab (T.ideal K i (args F o)) :=
  configuration_apart_induction p (fun _ _ p => triple_var p _ ▸ h.arg_mem_stab _ _ (args_ne n) (T.apart_frames (apart_prod.1 p).2 _) fun _ _ => T.apart_frames (apart_prod.1 p).2 _)
    (fun _ _ h k => by simpa using add_mem h k) fun _ _ h k => by simpa using mul_mem h k

theorem Basis.tower (B : Basis T K) (B' : Basis T K') (h : T.IsKernel K) (k : T.IsKernel K') (d : i ≠ j) {o} (n : o ≠ some i) :
    IsBasisMod MvPowerSeries.C (tower T K K' i j o) (fun _ : B.κ × B'.κ => 𝒪.ofConst F (T.perm i • B.p * T.perm j • B'.p)) fun m => B.vec i m.1 * B'.vec j m.2 := by
  have := h.tower k d (x := .id F) (p := fun _ => B.p) (p' := fun _ => B'.p) (args_isSubstitutable n) (by simp [Point.depth])
    ((lies_pair B.lies B'.lies).of (by simp +contextual [Pi.smul_def])) B.basis B'.basis
  simpa only [map_mul (𝒪.ofConst F).series, NHom.series_inVar, vec, Refine.tower] using this

theorem lat_tower (h : T.IsKernel K) (k : T.IsKernel K') (d : i ≠ j) {o} (n : o ≠ some i) : Lat (triple T) (sub (tower T K K' i j o)) := by
  obtain ⟨B⟩ := nonempty_basis h
  obtain ⟨B'⟩ := nonempty_basis k
  refine .of_basis (B.tower B' h k d n) (S := univ) ?_ (triple T, T.frames) fun a p =>
    RIdeal.mem_stab_sup (triple_mem_stab h n p) (triple_mem_stab k (o := none) nofun p)
  rw [tower, SeriesSpace.IsKernel.ideal_eq B.gen (lies_prod.1 B.lies).1, SeriesSpace.IsKernel.ideal_eq B'.gen (lies_prod.1 B'.lies).1]
  exact (Nominal.lies (T.subst i (args F o) B.f, T.subst j (.pt (.id F)) B'.f)).of (by simp +contextual)

theorem len_tower (h : T.IsKernel K) (k : T.IsKernel K') (d : i ≠ j) {o} (n : o ≠ some i) {μ : Measure D} (e : meas T.pair (sub K') = μ.map (graph S))
    {a} (p : a ⫫ (triple T, T.frames)) : SLen ⊤ (tower T K K' i j o ⊔ img (triple T a)) =
      ∫⁻ τ, SLen ⊤ (RIdeal.push (S.int (o.elim 1 fun _ => τ)).series K ⊔ img (T.pair (lower S i τ a))) ∂μ := by
  obtain ⟨B⟩ := nonempty_basis h
  obtain ⟨B'⟩ := nonempty_basis k
  obtain ⟨u, w, s, t⟩ := B.exists_lower S h d n p
  obtain ⟨r, x⟩ := B'.scal_pair w
  have y : Scal (tower T K K' i j o) (fun m : B.κ × B'.κ => B.vec i m.1 * B'.vec j m.2) (triple T a) (.C (T.perm j • r)) := by
    refine ⟨RIdeal.mem_stab_sup s.1 (triple_mem_stab k (o := none) nofun p), fun m => ?_⟩
    have c : T.subst j (.pt (.id F)) B'.f ⫫ B.vec i m.1 := (B.lies_vec _).of_frame
      (T.subst_apart nofun (T.perm_apart (T.apart_others_of_lies (lies_prod.1 B'.lies).1) (Fin.val_injective.ne d.symm)))
    have := Submodule.add_mem_sup (RIdeal.mul_mem (s.2 m.1) (B'.vec j m.2)) (c.symm.comm.mem_stab _ ((x.map (T.subst j (.pt (.id F)))).2 m.2))
    rw [← SeriesSpace.IsKernel.ideal_eq B'.gen (lies_prod.1 B'.lies).1, B'.subst_b (by simp), T.subst_C] at this
    simpa [tower, sub_mul, mul_sub, mul_assoc, -args] using this
  let q := 𝒪.ofConst F (T.perm j • T.perm i • B.p)
  have z : q ⫫ T.frames 0 := NHom.apart _ (back_apart (T.perm_apart (T.apart_others_of_lies (lies_prod.1 (lies_prod.1 B.lies).2).1) (Fin.val_injective.ne d)))
  have x : Scal K' (fun k => (𝒪.ofConst F).series (B'.b k)) (T.pair (u * ConfigurationRing.var F 1 q + (1 - ConfigurationRing.var F 1 q))) (C (r * q + (1 - q))) := by
    simpa [T.pair_snd z, B'.gen] using (x.mul (B'.scal_const z)).add (B'.scal_const (sub_apart one_apart z))
  have l := (x.len_eq B'.basis).symm.trans (len_pair k (by apart))
  rw [e, (embedding_graph S).lintegral_map] at l
  convert congrArg ((Fintype.card B.κ : ℝ≥0∞) * ·) l using 1
  · rw [SLen, y.len_eq (B.tower B' h k d n), Fintype.card_prod, Nat.cast_mul, mul_assoc, ← len_smul (T.perm j), ← 𝒪.coe_smul]
    congr 4; simp only [q, smul_add, smul_sub, smul_mul', smul_one, map_mul, map_smul, T.perm_perm]; noncomm_ring
  · rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun τ => ?_
    have b := (IsBasisMod.division_at (f := B.f) (by rw [B.gen]; exact B.basis) (S.int (o.elim 1 fun _ => τ)) (by simp)).1
    simp only [S.int_const, NHom.series_series, int_comp_const] at b
    conv_lhs => rw [← B.gen, RIdeal.push_img]
    rw [SLen, (t τ).len_eq b, graph, Pt.len_pt, ← len_smul (T.perm i), ← len_smul (T.perm j), ← 𝒪.coe_smul, ← 𝒪.coe_smul]
    congr 3; simp [q, smul_sub]

variable (T) in
structure Family (K : Profile D → RIdeal (𝒪 F)⟦X⟧) : Prop where
  isKernel (P) : T.IsKernel (K P)
  meas (P) : meas T.pair (sub (K P)) = P.measure.map (graph S)
  anti : Antitone K
  shift (τ P) : RIdeal.push (S.int τ).series (K P) = K (P.shift τ)

def spot (i : Fin 2) (o : Option (Fin 2)) (q : D × D) := cfg S (place i (q.1 * o.elim 1 fun _ => q.2) q.2)

theorem continuous_spot (i o) : Continuous (spot S i o) := (continuous_cfg S).comp <| continuous_pi fun k => by
  refine .if_const _ ?_ ?_
  · cases o <;> dsimp <;> fun_prop
  · cases k <;> dsimp <;> fun_prop

theorem injective_spot (i o) : Injective (spot S i o) := fun p q h => by
  have k := cfg_inj S h none rfl
  obtain ⟨j, d⟩ := exists_ne i
  have e : p.2 = q.2 := by simpa [place, d] using k (some j)
  exact Prod.ext (by simpa [place, e] using k (some i)) e

variable {S}

theorem Family.len_eq {K} (h : Family S T K) (P) {a} (p : a ⫫ T.frames) : SLen ⊤ (K P ⊔ img (T.pair a)) = ∫⁻ σ, (graph S σ).len a ∂P.measure := by
  rw [len_pair (h.isKernel P) (T.apart_frames p 0), h.meas, (embedding_graph S).lintegral_map]

theorem Family.meas_tower {K} (h : Family S T K) (d : i ≠ j) {o} (n : o ≠ some i) (P A) :
    Refine.meas (triple T) (sub (tower T (K P) (K A) i j o)) = (P.measure.prod A.measure).map (spot S i o) := by
  have := regular_image (P.measure.prod A.measure) (continuous_spot S i o)
  have e := (continuous_spot S i o).measurableEmbedding (injective_spot S i o)
  refine (lat_tower (h.isKernel P) (h.isKernel A) d n).meas_eq (ConfigurationRing.var F none).hom (triple T, T.frames) (fun c p => by simp [triple_var p])
    (e.ae_map_iff.2 (.of_forall fun _ => cfg_above S rfl)) fun a p => (len_tower S (h.isKernel P) (h.isKernel A) d n (h.meas A) p).trans ?_
  rw [e.lintegral_map, lintegral_prod_symm' (fun q => (spot S i o q).len a) ((Pt.measurable_len a).comp e.measurable)]
  refine lintegral_congr fun τ => ?_
  rw [h.shift, h.len_eq _ (NHom.apart _ (apart_prod.1 p).2), Profile.lintegral_shift]
  refine lintegral_congr fun σ => ?_
  rw [← Pt.len_comap, graph, Pt.comap_pt, spot, cfg]
  congr 2
  exact ConfigurationRing.hom_ext (by simp [lower]) fun k a => by by_cases e : k = some i <;> simp [lower, place, e]

end QuaternionForms.Refine
