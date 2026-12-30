import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.Substitution

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
open PowerSeries (X C coeff)
open scoped PowerSeries

variable {F : Type} [VField F] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {m n : ℕ}

theorem ConfigurationRing.eq_of_apart {ι B H H' : Type} [Nonempty ι] [Ring B] [FunLike H (ConfigurationRing F ι) B] [NonUnitalRingHomClass H _ B] [FunLike H' (ConfigurationRing F ι) B]
    [NonUnitalRingHomClass H' _ B] (φ : H) (ψ : H') (h : ∀ i a, a ⫫ z → φ (ConfigurationRing.var F i a) = ψ (ConfigurationRing.var F i a)) {a} (k : a ⫫ z) : φ a = ψ a := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have m : a ∈ Subring.closure {b | ∃ i a, ConfigurationRing.var F i a = b} := RTensor.mem (c := fun _ : ι => 𝒪.ofConst F)
    (Q := Subring.closure {b | ∃ i a, ConfigurationRing.var F i a = b}) (fun a => Subring.subset_closure ⟨i, _, (ConfigurationRing.var F i).const a⟩)
    (fun i a => Subring.subset_closure ⟨i, a, rfl⟩) a
  have o : φ 1 = ψ 1 := by simpa using h i 1 (k.of fun _ _ => smul_one _)
  refine Subring.closure_induction (p := fun a _ => φ a = ψ a) ?_ (by simp) o (by simp +contextual) (by simp) (by simp +contextual)
    (Act.mem_closure_apart (by rintro g _ ⟨i, a, rfl⟩; exact ⟨i, g • a, by simp⟩) m k)
  rintro _ ⟨⟨i, a, rfl⟩, k⟩
  obtain ⟨b, e, l⟩ := (ConfigurationRing.var F i).hom.exists_preimage_apart k
  exact e ▸ h i b l

namespace SeriesSpace

variable (T : SeriesSpace F) {a : 𝒪 F} {u : Pair F}

theorem frames_spec : Pairwise (T.frames · ⫫ T.frames ·) ∧ (T.frames 0).fst = T.frame := by
  refine Classical.epsilon_spec (p := fun f : ℕ → Frame => Pairwise (f · ⫫ f ·) ∧ (f 0).fst = T.frame) ?_
  obtain ⟨f, p, -⟩ := Frame.exists_family ℕ T.frame
  obtain ⟨g, e⟩ := Frame.exists_smul_eq (f 0).fst T.frame
  exact ⟨fun i => g • f i, fun _ _ h => (p h).smul g, by simpa using e⟩

@[simp] theorem frames_zero_fst : (T.frames 0).fst = T.frame := T.frames_spec.2
theorem frames_apart {i j : ℕ} (h : i ≠ j) : T.frames i ⫫ T.frames j := T.frames_spec.1 h
theorem apart_frames (h : z ⫫ T.frames) (i) : z ⫫ T.frames i := (h.symm.apply i).symm
theorem apart_frame_of_zero (h : z ⫫ T.frames 0) : z ⫫ T.frame := T.frames_zero_fst ▸ Frame.apart_fst h
theorem apart_frame (h : z ⫫ T.frames) : z ⫫ T.frame := T.apart_frame_of_zero (T.apart_frames h 0)
theorem act_apart (h : T.frame ⫫ z) : T.act ⫫ z := (T.lies.of_frame h.symm).symm

theorem frames_inj {i j k l : ℕ} : T.frames i k = T.frames j l ↔ i = j ∧ k = l := by
  obtain rfl | h := eq_or_ne i j
  · simpa using (T.frames i).injective.eq_iff
  · simpa [h] using Frame.apart_frame.1 (T.frames_apart h) k l

theorem exists_permute (π : Equiv.Perm ℕ) : ∃ g : 𝔖, (∀ i, g • T.frames i = T.frames (π i)) ∧ ∀ s, (∀ i, s ∉ range (T.frames i)) → g s = s := by
  let j : ℕ × ℕ ↪ Site := ⟨fun p => T.frames p.1 p.2, fun _ _ h => Prod.ext_iff.2 (T.frames_inj.1 h)⟩
  exact ⟨Equiv.Perm.viaEmbedding (π.prodCongr (.refl ℕ)) j, fun i => Frame.smul_eq_iff.2 fun k => Equiv.Perm.viaEmbedding_apply _ j (i, k),
    fun s h => Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨p, e⟩ => h p.1 ⟨p.2, e⟩⟩

@[simp] theorem perm_zero : T.perm 0 = 1 := by simp [perm, discPerm]

theorem perm_spec (i) : T.perm i • T.frames 0 = T.frames i ∧ T.perm i • T.frames i = T.frames 0 ∧
    ∀ s, s ∉ range (T.frames 0) → s ∉ range (T.frames i) → T.perm i s = s := by
  obtain rfl | h := eq_or_ne i 0
  · simp
  simp only [perm, discPerm, h, ↓reduceIte]
  refine Classical.epsilon_spec (p := fun g : 𝔖 => g • T.frames 0 = T.frames i ∧ g • T.frames i = T.frames 0 ∧
    ∀ s, s ∉ range (T.frames 0) → s ∉ range (T.frames i) → g s = s) ?_
  obtain ⟨g, e, o⟩ := T.exists_permute (.swap 0 i)
  refine ⟨g, by simp [e], by simp [e], fun s p q => by_contra fun k => k (o s ?_)⟩
  rintro j ⟨l, rfl⟩
  refine k ?_
  rw [← Frame.smul_apply, e, Equiv.swap_apply_of_ne_of_ne] <;> rintro rfl
  exacts [p ⟨l, rfl⟩, q ⟨l, rfl⟩]

@[simp] theorem perm_frames (i) : T.perm i • T.frames 0 = T.frames i := (T.perm_spec i).1

structure Permutes (g : 𝔖) (π : ℕ → ℕ) : Prop where
  frames (i) : g • T.frames i = T.frames (π i)
  fixed (s) : (∀ i, s ∉ range (T.frames i)) → g s = s

theorem permutes_perm (i) : T.Permutes (T.perm i) (Equiv.swap 0 i) := by
  obtain ⟨p, q, r⟩ := T.perm_spec i
  refine ⟨fun j => ?_, fun s h => r s (h _) (h _)⟩
  rw [Equiv.swap_apply_def]; split_ifs with h k
  exacts [h ▸ p, k ▸ q, Frame.smul_eq_iff.2 fun l => r _ (by simp [T.frames_inj, Ne.symm h]) (by simp [T.frames_inj, Ne.symm k])]

theorem shuffle_spec (d : Fin m ↪ Fin n) :
    (∀ i : Fin m, T.shuffle d • T.frames i = T.frames (d i)) ∧ ∀ s, (∀ i, s ∉ range (T.frames i)) → T.shuffle d s = s := by
  refine Classical.epsilon_spec (p := fun g : 𝔖 => (∀ i : Fin m, g • T.frames i = T.frames (d i)) ∧ ∀ s, (∀ i, s ∉ range (T.frames i)) → g s = s) ?_
  obtain ⟨π, h⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin m => (i : ℕ)) (fun i => (d i : ℕ)) Fin.val_injective (Fin.val_injective.comp d.injective)
  obtain ⟨g, e, o⟩ := T.exists_permute π
  exact ⟨g, fun i => by rw [e, h], o⟩

@[simp] theorem shuffle_frames (d : Fin m ↪ Fin n) (i : Fin m) : T.shuffle d • T.frames i = T.frames (d i) := (T.shuffle_spec d).1 i

@[simp] theorem perm_inv (i) : (T.perm i)⁻¹ = T.perm i := by
  have p := T.permutes_perm i
  refine inv_eq_of_mul_eq_one_left (Equiv.ext fun s => ?_)
  by_cases! h : ∀ i, s ∉ range (T.frames i)
  · simp [p.fixed s h]
  · obtain ⟨j, l, rfl⟩ := h
    change (T.perm i • T.perm i • T.frames j) l = _
    rw [p.frames, p.frames]; simp

@[simp] theorem perm_perm (i) : T.perm i • T.perm i • z = z := by nth_rw 1 [← perm_inv, inv_smul_smul]

theorem perm_fixed {i : ℕ} (h : z ⫫ T.frames 0) (k : z ⫫ T.frames i) : T.perm i • z = z :=
  ((apart_frame_iff.1 h).inter (apart_frame_iff.1 k)).fixed fun s m => (T.perm_spec i).2.2 s m.1 m.2

theorem perm_fresh (h : z ⫫ T.frames) (i) : T.perm i • z = z := T.perm_fixed (T.apart_frames h _) (T.apart_frames h _)

theorem lies_off {f : ℕ → Frame} : z ⫫ f → Lies {s | ∀ i, s ∉ range (f i)} z
  | ⟨_, l, k⟩ => l.mono fun _ m i r => Frame.lies_iff.1 (k.apply i) r m

theorem shuffle_fresh (h : z ⫫ T.frames) (d : Fin m ↪ Fin n) : T.shuffle d • z = z := (lies_off h).fixed (T.shuffle_spec d).2
theorem apart_others (h : z ⫫ T.frames) : z ⫫ T.others := (h.symm.of fun _ e => funext fun j => congrFun e (j + 1)).symm
theorem zero_apart_others : T.frames 0 ⫫ T.others := Frame.apart_pi.2 fun _ => T.frames_apart (by simp)
theorem apart_others_of_lies (h : Lies (range (T.frames 0)) z) : z ⫫ T.others := (h.of_frame T.zero_apart_others.symm).symm

theorem lies_frames_zero (h : Lies (range T.frame) z) : Lies (range (T.frames 0)) z :=
  h.mono (by rw [← T.frames_zero_fst]; exact range_comp_subset_range _ (T.frames 0))

theorem lies_smul_frame {f : Frame} (h : Lies (range f) z) (g : 𝔖) : Lies (range (g • f : Frame)) (g • z) := (h.image g).mono (range_comp _ _).ge

theorem lies_perm (h : Lies (range (T.frames 0)) z) (i) : Lies (range (T.frames i)) (T.perm i • z) := by
  simpa only [perm_frames] using lies_smul_frame h (T.perm i)

theorem apart_of_others (h : z ⫫ T.others) : ∀ {j}, j ≠ 0 → z ⫫ T.frames j
  | j + 1, _ => (h.symm.apply j).symm

theorem perm_apart (h : z ⫫ T.others) {i j : ℕ} (d : i ≠ j) : T.perm i • z ⫫ T.frames j := by
  have := (T.apart_of_others h (j := Equiv.swap 0 i j) (by simpa [Equiv.swap_apply_eq_iff] using d.symm)).smul (T.perm i)
  rwa [(T.permutes_perm i).frames, Equiv.swap_apply_self] at this

theorem shuffle_perm (h : z ⫫ T.others) (d : Fin m ↪ Fin n) (i : Fin m) : T.shuffle d • T.perm i • z = T.perm (d i) • z := by
  rw [← mul_smul]
  refine (lies_off h).congr fun s o => ?_
  by_cases! k : ∀ i, s ∉ range (T.frames i)
  · simp [(T.permutes_perm _).fixed s k, (T.shuffle_spec d).2 s k]
  · obtain ⟨_ | j, l, rfl⟩ := k
    · change (T.shuffle d • T.perm i • T.frames 0) l = (T.perm (d i) • T.frames 0) l
      rw [perm_frames, perm_frames, shuffle_frames]
    · exact (o j ⟨l, rfl⟩).elim

theorem exists_lies_frames_zero [Nominal γ] (z : γ) : ∃ g : 𝔖, (∀ s ∈ range T.frame, g s = s) ∧ Lies (range (T.frames 0)) (g • z) := by
  obtain ⟨S, c, l⟩ := exists_lies z
  have := (c.mono (sdiff_subset (t := range T.frame))).to_subtype
  have L {U} : Lies U (fun s : ↥(S \ range T.frame) => s.1) ↔ ∀ s : ↥(S \ range T.frame), Lies U s.1 := lies_pi
  obtain ⟨f, h, k⟩ := (apart_frame_iff (f := T.frame).2 (L.2 fun s => ⟨{s.1}, singleton_subset_iff.2 s.2.2, by simp, by simp⟩)).exists_frame
  obtain ⟨g, p, q⟩ := Frame.exists_perm₁ h (b := (T.frames 0).snd) (by simpa only [frames_zero_fst] using Frame.snd_apart_fst (a := T.frames 0))
  refine ⟨g, by simpa using Frame.smul_eq_iff.1 p, ?_⟩
  have o : Lies (range (T.frames 0)) (g • (T.frame, f)) := by
    rw [Prod.smul_mk, p, q, ← T.frames_zero_fst]
    exact (T.frames 0).lies.of fun h e => by simp only [Prod.smul_mk, Frame.smul_fst, Frame.smul_snd, e]
  rw [lies_smul_iff] at o ⊢
  refine o.of fun h e => l.fixed fun s m => ?_
  simp only [Prod.smul_mk, Prod.mk.injEq, Frame.smul_eq_iff] at e
  by_cases r : s ∈ range T.frame
  · obtain ⟨n, rfl⟩ := r; exact e.1 n
  · exact congrFun (k.fixed (g := h) (by simpa using e.2)) ⟨s, m, r⟩

theorem exists_fixed_lies [Nominal γ] (z : γ) : ∃ g : 𝔖, g • T.frame = T.frame ∧ Lies (range (T.frames 0)) (g • z) :=
  (T.exists_lies_frames_zero z).imp fun _ h => ⟨T.frame.lies.fixed h.1, h.2⟩

theorem lies_actOver {R : Type} [NRing R] (c : Const F →ᵣ R) : Lies (range T.frame) (T.actOver c) := T.lies.of fun g e => by simp [actOver, e]

theorem pair_spec : T.pair.Unital ∧ Lies (range (T.frames 0)) T.pair ∧
    ∀ a, a ⫫ T.frames 0 → T.pair (ConfigurationRing.var F 0 a) = T.actOver (𝒪.ofConst F) a ∧ T.pair (ConfigurationRing.var F 1 a) = C a := by
  refine Classical.epsilon_spec (p := fun ρ : Act (Pair F) (𝒪 F)⟦X⟧ => ρ.Unital ∧ Lies (range (T.frames 0)) ρ ∧
    ∀ a, a ⫫ T.frames 0 → ρ (ConfigurationRing.var F 0 a) = T.actOver (𝒪.ofConst F) a ∧ ρ (ConfigurationRing.var F 1 a) = C a) ?_
  let ρ : Fin 2 → Act (𝒪 F) (𝒪 F)⟦X⟧ := ![T.actOver (𝒪.ofConst F), (Series.constHom _ _).toAct]
  have l : Lies (range T.frame) ρ := lies_pi.2 (Fin.forall_fin_two.2 ⟨T.lies_actOver _, .of_fixed fun _ => NHom.smul_toAct _⟩)
  have d : ρ 1 ⫫ ρ 0 := NHom.toAct_apart
  obtain ⟨τ, -, o, -, h⟩ := RTensor.exists_act (z := ()) (fun _ : Fin 2 => 𝒪.ofConst F) ((Series.constHom Unit _).comp (𝒪.ofConst F)).toAct ρ
    (Fin.forall_fin_two.2 ⟨Act.agrees_of_apart T.frame fun a h => by simp [ρ, actOver_apply, T.const h]; rfl, fun _ _ _ => rfl⟩)
    (by simp [Pairwise, Fin.forall_fin_two, d.commutes, d.symm.commutes]) apart_unit apart_unit
  obtain ⟨g, p, q⟩ := T.exists_lies_frames_zero τ
  have k (i) (a : 𝒪 F) (f : a ⫫ T.frames 0) : (g • τ) (RTensor.inj _ i a) = ρ i a := by
    have := (h i).smul g
    rw [(l.apply i).fixed p, Act.smul_comp, NHom.smul_toAct] at this
    exact this.apply_hom (q.of_frame f) ((T.lies_frames_zero (l.apply i)).of_frame f)
  have u : (g • τ) 1 = 1 := by simp [Act.smul_apply, o]
  exact ⟨(g • τ :), ⟨u⟩, q, fun a f => ⟨k 0 a f, k 1 a f⟩⟩

instance unital_pair : T.pair.Unital := T.pair_spec.1
theorem lies_pair : Lies (range (T.frames 0)) T.pair := T.pair_spec.2.1
theorem pair_fst (h : a ⫫ T.frames 0) : T.pair (ConfigurationRing.var F 0 a) = T.actOver (𝒪.ofConst F) a := (T.pair_spec.2.2 a h).1
theorem pair_snd (h : a ⫫ T.frames 0) : T.pair (ConfigurationRing.var F 1 a) = C a := (T.pair_spec.2.2 a h).2
theorem pair_apart_others (h : u ⫫ T.frames) : T.pair u ⫫ T.others := Act.apply_apart (T.apart_others_of_lies T.lies_pair) (T.apart_others h)

end SeriesSpace
end QuaternionForms
