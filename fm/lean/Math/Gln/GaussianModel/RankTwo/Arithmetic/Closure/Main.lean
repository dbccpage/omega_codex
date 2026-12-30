import Gln.GaussianModel.RankTwo.Arithmetic.Closure.ConstantRemoval
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Existence
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Germs

noncomputable section

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology
open GaussianFoundations.Flow (line)

namespace Closure
variable {L : Lin} [World L] [Large L] {Θ : Integers.Theta L} (C : Closure Θ)

theorem exists_neutral_translation : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb (C.germs C.field) L'), Large L' ∧ φ.KeepsSlopes ∧
    ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, C.field A → Neutral (τ (udiag infinity L A)) ∧ τ (C.far A) = φ A := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨j, keeps, -, diag⟩ := Λ.exists_ext
  have big : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ) atTop := tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨ψ, low⟩ := Interpolation.exists_emb Λ C.flow (fun ι _ B b ε pos => by
    obtain ⟨A, c, a, d, h⟩ := C.exists_ht b pos
    refine ⟨c, fun u => ?_⟩
    have h := C.move_one _ a ▸ h (line.pos u, 0) 1
    exact ⟨C.flow u A, h.1, by rw [(C.flow u).dist_eq a b, dist_comm]; exact d.le, h.2⟩) big
  obtain ⟨L', _, χ, keeps', large⟩ := GaussianFoundations.Large.exists_large (C.old.map j.weak).primes (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨τ, first, second⟩ := PartialFieldEmb.exists_sup (k := C.field.image (udiag infinity L)) (F := C.far.range)
    (χ.toFieldEmbedding.compPartialFieldEmb (ψ.comp ((udiag infinity L).invOn.restrict ((SubField.gc _).monotone_l le_top)) (by rintro _ _ _ ⟨A, a, rfl⟩; change C.field ((udiag infinity L).invOn _); simpa)))
    ((χ.comp j).toFieldEmbedding.compPartialFieldEmb C.far.symm) (by
      rintro ι _ _ _ ⟨B, b, rfl⟩ ⟨A, a, rfl⟩
      change rk (χ (j (C.far.symm (C.far B))) ⊓ χ (ψ ((udiag infinity L).invOn (udiag infinity L A)))) = rk (C.far B ⊓ udiag infinity L A)
      have f := IsFunction.move (C := C) b; have g := IsFunction.const (F := C.field) a
      rw [C.far.symm_apply_apply b, SitedFieldEmbedding.invOn_apply, ← Hom.map_inf, Emb.rk_eq, far_apply, ← C.germ_const, ← f.germ_inf g]
      refine tendsto_nhds_unique (Λ.tendsto_rk (Λ.to_inf (diag B) (low a).2))
        (((f.inf g).tendsto_rk.comp (f := fun n : ℕ => (((n : ℝ), 0), 1)) (tendsto_comap_iff.2 (tendsto_remote.2 big))).congr fun n => ?_)
      have m := C.flow.mem (line.real (-n)) a
      rw [← (C.flow (line.real n)).rk_eq (C.field.inf b m), PHom.map_inf _ b m]
      simp [C.move_one _ b, a, ← line.real_add, C.flow_apply (X := B)])
  refine ⟨L', _, χ.comp j, τ.restrict (C.germs_le.2 ⟨fun _ _ A a => SubField.sup_left ⟨A, a, rfl⟩, fun _ _ B b => SubField.sup_right ⟨B, b, rfl⟩⟩),
    large, (keeps'.comp keeps).slopes, fun {_ _ A} a => ?_⟩
  rw [PartialFieldEmb.restrict_apply, PartialFieldEmb.restrict_apply, first ⟨A, a, rfl⟩, second ⟨A, a, rfl⟩]
  exact ⟨by change Neutral (χ (ψ ((udiag infinity L).invOn _))); simpa using (low a).1, congrArg (χ.comp j ·) (C.far.symm_apply_apply a)⟩

variable [Sheaves L] [Places L]

theorem closed : IsClosure (C.germs C.field) (C.germs C.field) := by
  obtain ⟨L', _, φ, τ, _, keeps, h⟩ := C.exists_neutral_translation
  let σ := τ.comp ((udiag infinity L).toPartialFieldEmb C.field) fun _ _ _ => C.udiag_mem
  have range F [i : C.Has F] : (τ.restrict (C.germs_mono (F := F))).range = σ.range ⊔ F.image φ.toFieldEmbedding := by
    refine le_antisymm ((PartialFieldEmb.range_le _).2 fun _ _ _ x => ((C.germs_le (E := into τ (σ.range ⊔ F.image φ.toFieldEmbedding))).2 ⟨?_, ?_⟩ x).2) (sup_le ?_ ?_)
    · exact fun _ _ A a => ⟨C.udiag_mem a, SubField.sup_left ⟨A, a, rfl⟩⟩
    · exact fun _ _ B b => ⟨C.far_mem (i.le b), SubField.sup_right ⟨B, b, (h (i.le b)).2.symm⟩⟩
    · rintro _ _ _ ⟨A, a, rfl⟩; exact ⟨_, C.udiag_mem a, rfl⟩
    · rintro _ _ _ ⟨B, b, rfl⟩; exact ⟨_, C.far_mem b, (h (i.le b)).2⟩
  have r := Integers.rich C.constants_le
  have r' := range C.old.field ▸ (C.germs_isRich C.old.field).range (τ.restrict C.germs_mono)
  have cl := Constants.isClosure_sup φ (σ.restrict C.isClosure_base.1.le)
    (fun {_ _ X} n => by rw [← (h (C.constants_le n)).2]; simp only [far_apply, C.move_const _ _ n, germ_const]; rfl) (k := σ.range)
    (σ.range_le.2 fun _ _ _ a => (h a).1) ((PartialFieldEmb.range_le _).2 fun _ _ _ a => σ.range_self (C.isClosure_base.1.le a))
    ((C.isClosure.self (Integers.rich Θ.constants_le)).closed_range r σ) (r.range σ) r' keeps C.isClosure_base
  have e : τ.range = _ := range C.field
  exact .of_closed_range (C.germs_isRich _) τ (e ▸ cl.self r')

theorem isClosure_germs : IsClosure (C.germs Θ.field) (C.germs C.field) :=
  ⟨C.galExt.isGaloisExt, fun _ _ _ j _ g => (C.closed.image j).galois_le g ((C.germs_isRich _).image j) ((SubField.gc j).monotone_l C.germs_mono)⟩

instance (F) [C.Has F] : IsRich (C.germs F).lin := ⟨.of_image (C.germs F).incl (by rw [← SitedFieldEmbedding.range, SubField.range_incl]; exact C.germs_isRich F)⟩

end Closure

instance closures : Closures := ⟨fun C => C.isClosure_germs⟩

end RankTwoForms.Arithmetic
