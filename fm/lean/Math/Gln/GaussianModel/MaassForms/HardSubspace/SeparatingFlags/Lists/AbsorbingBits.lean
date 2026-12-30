import Gln.GaussianModel.MaassForms.HardSubspace.Scales.SeparatingSubspace
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.SingleList

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Lists
open GaussianFoundations Scales Set Lin.Sub Function
variable {L : Lin} {A R P β ρ κ : Type}

@[simps] def join (f : A ⊕ R ≃ P) : (A → Bool) × (R → Bool) ≃ (P → Bool) where
  toFun x p := Sum.elim x.1 x.2 (f.symm p)
  invFun u := (fun a => u (f (.inl a)), fun r => u (f (.inr r)))
  left_inv _ := by simp
  right_inv _ := funext (f.surjective.forall.2 (by simp))

def select (E : β × ρ ≃ κ) (g : ρ → Mat β β) : Mat κ κ :=
  .of (fun v k => (g (E.symm k).2).app (fun b => v (E (b, (E.symm k).2))) (E.symm k).1) fun f _ _ => Mat.app_natural _ f _ _

@[simp] theorem select_app {M : Type} [AddCommGroup M] (E : β × ρ ≃ κ) (g) (v : κ → M) (x) : (select E g).app v (E x) = (g x.2).app (fun b => v (E (b, x.2))) x.1 := by
  simp [select]

variable [World L] [Finite A] [Finite R] [Finite P]

variable (β) in
def packing [Finite β] [Finite ρ] [Nonempty ρ] {Φ : L.Sub (ρ ⊕ Unit)} (p : IsPacking Φ) : GaussianFoundations.Flag.Map (L.Sub (β × ρ)) (L.Sub β) :=
  ⟨pack (packAlong β Φ), fun _ _ => pack_mono, (p.along β).pack_bot, (p.along β).pack_top, 1, fun X Z l => by
    generalize packAlong β Φ = Ψ
    rw [one_mul, ← excess_of_ge₂ l, ← excess_of_ge₂ (pack_mono l)]
    exact (excess_map_le₃ ..).trans ((excess_inf_inf ..).trans (by simpa using excess_comap_le₄ (.fst : Mat (_ ⊕ β) _) Z X))⟩

theorem exists_absorb (f : A ⊕ R ≃ P) {y : SubspaceFlag₂ L (P → Bool)} (n : ∀ t, Neutral (y t)) (b : Bounded y) : ∃ z : SubspaceFlag₂ L (A → Bool), (∀ t, Neutral (z t)) ∧ Bounded z ∧
    exchangeDisplacement z univ = exchangeDisplacement y (range (f ∘ .inl)) ∧ ∀ g l, Lowers (select (join f) fun _ => g) y l → Lowers g z l := by
  let Y := y.map (rename (join f).symm)
  obtain ⟨T, cT, o⟩ : ∃ S : Set Site, S.Countable ∧ ∀ t : ℚ, On S (Y t) := Site.exists_large (eventually_countable_forall.2 fun _ => eventually_on _)
  replace o : ∀ t, On T (Y t) := Y.in_of_dense (On.closed _ _) (Rat.denseRange_cast.mono (range_subset_iff.2 o))
  obtain ⟨Φ, p, bd, h, off⟩ := exists_fresh_packing L (R → Bool) cT
  let F := packing (A → Bool) p
  refine ⟨Y.map F, fun t => Neutral.pack (Neutral.packAlong ⟨bd, h⟩) (Neutral.reindex (Neutral.left (n t))), (b.map _).map _, ?_, fun g l k t => ?_⟩
  · let C (E : (A → Bool) × (A → Bool) ≃ (A → Bool) × (A → Bool)) : GaussianFoundations.Flag.Map (L.Sub ((A → Bool) × (R → Bool))) (L.Sub (_ × (R → Bool))) :=
      spread (Equiv.trans ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩ (E.prodCongr (.refl _)))
    have c E X : spread E (F X) = pack (packAlong _ Φ) (C E X) := .symm <| (p.along _).pack_eq fun v w m => by
      simp only [C, mem_spread]
      exact forall_congr' fun k => ((p.along _).mem_pack_iff (mem_packAlong.2 fun b => mem_packAlong.1 m (E (b, k)))).symm
    have g E E' : gap ((Y.map F).map (spread E)) ((Y.map F).map (spread E')) = gap (Y.map (C E)) (Y.map (C E')) := by
      rw [gap, gap, Flag.joint_eq (J := (Nat.card (R → Bool) : NNReal)⁻¹ • (Y.map (C E)).joint (Y.map (C E'))) _ _ fun s t => ?_]
      · rw [MeasureTheory.Measure.map_smul _ (by fun_prop), smul_smul, ← mul_inv, ← Nat.cast_mul, ← Nat.card_prod]
      have : On T (C E (Y s) ⊓ C E' (Y t)) := Class.inf _ (Class.reindex _ (Class.left _ (o s))) (Class.reindex _ (Class.left _ (o t)))
      rw [MeasureTheory.measureReal_nnreal_smul_apply, Flag.joint_quadrant]; simp only [Flag.map_apply, c]
      rw [← (p.along _).pack_inf, (p.along _).rk_pack (On.indep this off (by grind)).base, p.rk_base, mul_comm]; rfl
    let e (s : A ↪ A ⊕ A) : P ↪ (A ⊕ A) ⊕ R := f.symm.toEmbedding.trans (.sumMap s (.refl _))
    have l (u : P → Bool) z : extend (e .inl) u z = Sum.elim (Sum.elim (u ∘ f ∘ .inl) (z ∘ .inl ∘ .inr)) (u ∘ f ∘ .inr) :=
      extend_eq (f.surjective.forall.2 (by simp [e])) (by simp [e, f.surjective.forall])
    have r (u : P → Bool) z : extend (e .inr) u z = Sum.elim (Sum.elim (z ∘ .inl ∘ .inl) (u ∘ f ∘ .inl)) (u ∘ f ∘ .inr) :=
      extend_eq (f.surjective.forall.2 (by simp [e])) (by simp [e, f.surjective.forall])
    rw [← whole_eq, whole, g, exchangeDisplacement, ← Apart.gap_eq (e := e .inr) (f := e .inl) (by simp [Scales.Apart, e, f.surjective.forall]), ← gap_rename triple]
    congr 2 <;> ext t v <;> simp only [C, Y, Flag.map_apply, mem_spread, mem_rename, mem_push, l, r] <;> refine ⟨fun h z => ?_, fun h z => h (Sum.elim (Sum.elim z z) default)⟩
    exacts [h (z ∘ .inl ∘ .inl), h (z ∘ .inl ∘ .inr)]
  refine (pack_mono (show Y t ≤ (Y (t - l)).comap (g.left _) from fun v m => mem_rename.2 ?_)).trans (p.pack_comap g _).le
  convert k t _ (mem_rename.1 m) using 1
  exact funext ((join f).surjective.forall.2 (by simp [-join_symm_apply]))

end Maass.HardSubspace₂.SeparatingFlags₂.Lists
