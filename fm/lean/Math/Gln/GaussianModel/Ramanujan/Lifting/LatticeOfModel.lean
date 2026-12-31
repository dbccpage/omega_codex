import Gln.GaussianModel.Ramanujan.Lifting.FlatQuotient
import Gln.GaussianModel.Ramanujan.Lifting.FibreQuotients

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety TensorProduct Finset Filter
open scoped PowerSeries

variable {k : Type} [Field k] {P : Variety k} {𝒜 : P.Alg} {C : ℕ → LenCat k} {L N : GrMod 𝒜.deg (Fam C)} {n : ℕ} {U : Tors (C n)} {B : P.Params}
  {a : B.τ → k⟦X⟧} {h b : P.G} {I : Ideal (P.extend k⟦X⟧).A} {q : L ⟶ N}

variable (𝒜 B) in
abbrev eqns : Set 𝒜.B := .range (algebraMap P.A 𝒜.B ∘ B.eqn)

variable (B) in
abbrev order : Fin (univ : Finset B.τ).toList.length → B.τ := univ.toList.get

theorem range_order {α : Type} (f : B.τ → α) : Set.range (fun i => f (order B i)) = .range f :=
  Function.Surjective.range_comp (f := order B) (fun v => List.get_of_mem (by simp)) f

variable (B a) in
def OnArc (N : GrMod 𝒜.deg (Fam C)) : Prop := ∀ v b c, (under N).act b c (B.eqn v) = a v • (under N).act b c (B.lead (B.block v))

theorem onArc [Lin L] (H : ∀ b, IsQuot I q b) (l : arcIdeal B a ≤ I) : OnArc B a N := fun v b c => by
  have := (H c).kills _ (l (Ideal.subset_span ⟨v, rfl⟩)) b
  dsimp only [arcForm] at this
  rw [map_sub, act_tmul, act_tmul, one_smul, Preadditive.sub_comp, sub_eq_zero, Linear.smul_comp] at this
  exact (H b).epi.1 _ _ (by simpa using this)

theorem OnArc.torsion (o : OnArc B a N) (arc : IsArc a) : Torsion (eqns 𝒜 B) N := by
  rintro n U _ ⟨v, rfl⟩
  have pow (d : ℕ) (b c) : (under N).act b c (B.eqn v ^ d) = a v ^ d • (under N).act b c (B.lead (B.block v) ^ d) := by
    induction d generalizing b with
    | zero => simp
    | succ d ih => rw [pow_succ, (under N).act_mul c _ (B.eqn_mem v) rfl, o, ih, pow_succ (B.lead _), (under N).act_mul c _ (B.lead_mem _) rfl,
        Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ']
  obtain ⟨e, z⟩ := Tors.exists_pow U
  filter_upwards [eventually_ge_atTop e] with d l b c
  obtain ⟨x, hx⟩ := pow_dvd_pow_of_dvd_of_le (PowerSeries.X_dvd_iff.2 (arc.zero v)) l
  have kill (f : (Fam.ev U).obj (N.obj b) ⟶ (Fam.ev U).obj (N.obj c)) : ϖ k ^ e • f = 0 := by
    simpa using ((Fam.level n).obj (N.obj b)).congr_map z =≫ f
  rw [Function.comp_apply, ← map_pow]
  exact ((Fam.ev U).congr_map (pow d b c)).trans (by rw [(Fam.ev U).map_smul, hx, mul_smul, kill])

theorem OnArc.killed (o : OnArc B a N) (arc : IsArc a) (t : Thin U) (v b c) : (red N U).act b c (B.eqn v) = 0 :=
  ((Fam.val U).congr_map (o v b c)).trans (by rw [Fam.val_smul t, arc.zero, zero_smul])

abbrev redMap (q : L ⟶ N) (U : Tors (C n)) : red L U ⟶ red N U := underMap ((GrMod.mapCoefficientsFunctor _ (Fam.val U)).map q)

variable (L B h) in
structure Source : Prop where
  polarises : P.Polarises h
  flat (a : P.G) : Fam.Flat (L.obj a)
  good : ∀ᶠ g in far h, ∀ n (U : Tors (C n)), (red L U).el.Good g
  regular (n : ℕ) (U : Tors (C n)) : P.RegularSeq (red L U).el (B.forms.map Form.val)
  deep : ∃ g, ∀ n (U : Tors (C n)), (red L U).el.Deep P.dim h g

variable [P.Projective]

theorem IsQuot.presents [Lin L] [(P.extend k⟦X⟧).Homog I] (H : IsQuot I q b) (t : Thin U) : Presents (redMap q U).el (I.map (special P) • ⊤) b := by
  refine ⟨fun m d => ?_, fun m d => ?_⟩ <;> obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 d
  · have := H.epi
    obtain ⟨m, rfl⟩ := (epi_iff_elements (FreydMitchellEmbedding _) _).1 ((Fam.val U).map_epi (q.app b)) m
    exact ⟨_, (red L U).of_mem (FreydMitchellEmbedding _) m, GrMod.modMap_of ..⟩
  · rw [GrMod.modMap_of, GrMod.of_eq_zero]; exact H.ker t m

namespace Source
variable (H : Source L B h)
include H

theorem good_deep {M : P.Mod} {f : (red L U).el ⟶ M} (p : ∀ b, Presents f (B.ideal • ⊤) b) (g : P.G) :
    letI d (T : Finset _) := ∑ i ∈ T, (B.form (order B i)).deg
    ((∀ T, (red L U).el.Good (g - d univ + d T)) →
        M.Good g ∧ ∀ p ≠ Fintype.card B.τ, (red L U).el.KoszulExact (fun i => B.form (order B i)) p (g - d univ)) ∧
      ∀ D, (∀ T, (red L U).el.Deep (D + Fintype.card B.τ) h (g - d univ + d T)) → M.Deep D h g := by
  have ker : f.hom.ker = B.ideal • ⊤ := le_antisymm (Mod.le_of_homog _ fun b m d => ((p b).ker m d).1) (Mod.le_of_homog _ fun b m d => ((p b).ker m d).2)
  have e : B.forms.map Form.val = .ofFn fun i => (B.form (order B i)).val := List.ext_getElem (by simp) (by simp [Params.forms])
  have := good_deep_modIdeal (s := fun i => B.form (order B i)) (RegularSeq.exists_d_eq (e ▸ H.regular n U))
    ((Mod.surjective_iff f).2 fun b m d => ((p b).onto m d).imp fun _ => And.right)
    (fun m => by rw [range_order fun v => (B.form v).val]; exact SetLike.ext_iff.1 ker m) (g - ∑ i, (B.form (order B i)).deg)
  rw [sub_add_cancel, show Fintype.card (Fin _) = Fintype.card B.τ by simp] at this
  exact this.imp_right fun e D => e D h

theorem koszul : ∀ᶠ g in far h, ∀ n (U : Tors (C n)), ∀ p ≠ Fintype.card B.τ, (red L U).el.KoszulExact (fun i => B.form (order B i)) p g := by
  filter_upwards [eventually_all.2 fun T : Finset _ => far_add H.good (∑ i ∈ T, (B.form (order B i)).deg)] with g e n U
  have := (H.good_deep (f := (red L U).el.toQuot (B.ideal • ⊤)) (fun _ => ⟨fun _ => id, fun _ _ => Submodule.Quotient.mk_eq_zero _⟩)
    (g + ∑ i, (B.form (order B i)).deg)).1
  simp only [add_sub_cancel_right] at this
  exact (this fun T => e T n U).2

theorem good_quot : ∀ᶠ g in far h, ∀ n (U : Tors (C n)) (M : P.Mod) (f : (red L U).el ⟶ M), (∀ b, Presents f (B.ideal • ⊤) b) → M.Good g :=
  (eventually_all.2 fun T : Finset _ => far_sub (far_add H.good (∑ i ∈ T, (B.form (order B i)).deg)) (∑ i, (B.form (order B i)).deg)).mono
    fun g e n U _ _ p => ((H.good_deep p g).1 fun T => e T n U).1

theorem deep_quot (g : P.G) : ∀ᶠ r : ℕ in atTop, ∀ n (U : Tors (C n)) (M : P.Mod) (f : (red L U).el ⟶ M), (∀ b, Presents f (B.ideal • ⊤) b) →
    ∀ i < P.dim - Fintype.card B.τ, (M.H i).deg (g - r • h) = ⊥ := by
  obtain ⟨g₀, deep⟩ := H.deep
  have e (g) : ∀ᶠ r : ℕ in atTop, ∀ n (U : Tors (C n)), (red L U).el.Deep P.dim h (g - r • h) :=
    let ⟨r, d⟩ := Mod.exists_deep H.polarises.ample H.polarises.ample P.dim g₀ g
    (eventually_ge_atTop r).mono fun _ l n U => (d _ (deep n U)).mono l
  filter_upwards [eventually_all.2 fun T : Finset _ => e (g - ∑ i, (B.form (order B i)).deg + ∑ i ∈ T, (B.form (order B i)).deg)] with r e n U M f p i l
  simpa only [zero_smul, sub_zero] using (H.good_deep p (g - r • h)).2 (i + 1)
    (fun T => by convert (e T n U).of_le (show i + 1 + Fintype.card B.τ ≤ _ by omega) using 1; abel) i i.lt_add_one 0

variable [Lin L]

theorem flat_arc : ∀ᶠ b in far h, ∀ a N (q : L ⟶ N), IsArc a → IsQuot (arcIdeal B a) q b → Fam.Flat (N.obj b) := by
  filter_upwards [far_sub H.koszul (∑ i, (B.form (order B i)).deg)] with b e a N q arc quot
  refine quot.flat (s := fun i => arcForm B a (order B i)) H.flat (congrArg Ideal.span (range_order fun v => (arcForm B a v).val))
    fun n U _ => lifts_of_koszul fun p ne => ?_
  rw [show (fun i => specialForm (arcForm B a (order B i))) = fun i => B.form (order B i) from funext fun _ => Form.ext rfl (special_arcForm arc _)]
  exact e n U p (by simpa using ne)

theorem flat_model (a : B.τ → k⟦X⟧) (J : Ideal P.A) [P.Homog J] (flat : ∀ n (U : Tors (C n)), P.FlatOn (P.zeros J) (red L U).el) :
    ∀ᶠ b in far h, ∀ N (q : L ⟶ N), IsQuot (model B a J) q b → Fam.Flat (N.obj b) := by
  obtain ⟨_, s, hs⟩ := exists_forms (IsNoetherian.noetherian (model B a J))
  filter_upwards [eventually_injective (flatLimit B a J) (H := fun M => ∃ (n : ℕ) (U : Tors (C n)), (red L U).el = M)
    (H.good.mono fun _ e _ ⟨n, U, z⟩ => z ▸ e n U) fun _ ⟨n, U, z⟩ => z ▸ (flat n U).mono fun _ => le_trans (α := Ideal P.A) le_flatLimit] with b e N q quot
  exact quot.flat H.flat hs fun n U _ => lifts_of_tensor (J := flatLimit B a J) hs rfl (e _ ⟨n, U, rfl⟩)

end Source

end RamanujanBound.Lift
