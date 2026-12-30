import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.DerivativeBound
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.DilationIndependence

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss ValuedField HugePrime Smooth
attribute [local irreducible] Acts.op

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} (Φ : HugePrime Q W)
  {ι κ : Type} [Finite ι] [Finite κ]

namespace Smooth

def fields : Filter (Σ x : Scene Φ, SubField x.F.K) := .ofCountableInter
  {s | ∃ B₁ : SubField Φ.Star, IsPart B₁ ∧ B₁ ≤ Φ.bounded ∧ ∀ᶠ x in scenes Φ, ∀ B : SubField x.F.K, (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Φ.Star.Sub ι⦄, B₁ X → B (x.σ.emb X)) → ⟨x, B⟩ ∈ s}
  (fun S c h => by
    have := c.to_subtype
    choose B p l h using fun s : S => h s.2
    have : Countable (Shrink.{0} S) := .of_equiv _ (equivShrink.{0} S)
    exact ⟨iSup B, (equivShrink.{0} S).symm.iSup_comp (g := B) |>.subst (motive := IsPart) (IsPart.iSup fun _ => p _), iSup_le l,
      (eventually_countable_forall.2 h).mono fun _ h _ k s m => h ⟨s, m⟩ _ fun _ _ _ x => k (le_iSup B _ x)⟩)
  (by rintro _ _ ⟨B, p, l, h⟩ s; exact ⟨B, p, l, h.mono fun _ h B k => s (h B k)⟩)

instance : CountableInterFilter (fields Φ) := inferInstanceAs (CountableInterFilter (.ofCountableInter ..))

variable {Φ}

theorem eventually_scene {p : Scene Φ → Prop} (h : ∀ᶠ x in scenes Φ, p x) : ∀ᶠ y in fields Φ, p y.1 :=
  have ⟨B, a, b, _⟩ := (fields Φ).univ_sets; ⟨B, a, b, h.mono fun _ h _ _ => h⟩

theorem eventually_bounded {X : Φ.Star.Sub ι} (f : finitary X) (b : Φ.bounded X) : ∀ᶠ y in fields Φ, y.2 (y.1.σ.emb X) :=
  ⟨_, .single f, SubField.single_le.2 b, .of_forall fun _ _ h => h (SubField.single_self X)⟩

variable [Q.Saturated] [Q.Interpolation] [HasCopies L] [Φ.Bounds]

theorem eventually_hasMap {f : L.Map ι κ} {S : Set Site} (s : S.Finite) (o : (On S).HasMap f) : ∀ᶠ y in fields Φ, y.2 (value y.1.F fun _ => f.graph) := by
  filter_upwards [eventually_scene (eventually_names_of_finite_support s fun _ => o), eventually_bounded ⟨S, s, Φ.baseUltrapowerEmb.on o⟩ (Φ.bounded_diag_baseSubspace _)] with y n m
  exact (congrArg (y.2 ·) n.eq).mp m

theorem traceless (A : Planes.Frame W (.N τ)) : ∀ᶠ y in fields Φ, ∀ (P : y.1.F.Polys) (c : y.1.F.I → ℤ), P.frame = A →
    (∀ᶠ i in y.1.F.𝒰, ¬((y.1.F.q i : ℕ) : ℤ) ∣ c i) → Traceless P y.2 c := by
  obtain ⟨V, -, i, off⟩ := exists_infinite_off A.finite.countable
  obtain ⟨g, -, l⟩ := exists_perm_into Set.countable_empty A.finite.countable i (by simp)
  obtain ⟨r, d⟩ := exists_rig Φ (A.move g) A A.finite.countable le_rfl (off.mono_right (by simpa using l))
  choose n f using exists_fits (.N τ)
  have slide {n e} (f : Fits (.N τ) (.N τ) (Fin (n + 1)) e) := eventually_hasMap (Φ := Φ) (f := slide (Fin (n + 1)) r.both.toActs e) r.both.finite
    (by rw [slide, graded]; exact r.both.on_op _ _ (f.pow X_mem_powerRing).graded.entries)
  filter_upwards [eventually_scene r.eventually_auxiliaryBasisMemField, eventually_bounded ⟨_, r.finite, r.on_b⟩ r.bounded,
    eventually_countable_forall.2 fun j => (slide (f j)).and (slide (f j).zero),
    eventually_countable_forall.2 fun s : ℚ => eventually_hasMap (f := (A.move g).cut Unit s) (A.move g).finite (A.move g).on_jet,
    eventually_countable_forall.2 fun j : ℕ × ℕ × ℚ => eventually_hasMap A.finite
      (A.on_oper (κ := Fin j.1) (κ' := Fin j.1) (isMonic_at (Q := .N τ) (const_mem_integers j.2.1) j.2.2).rem)]
  rintro ⟨x, B⟩ named basis slides cuts rems P c rfl unit
  dsimp only at named basis slides cuts rems P c unit ⊢
  refine traceless_of unit (fun κ _ k => kernelAt_mem (natCast_mem _ k) B.closed fun m ε => Class.HasMap.preimage
    ((congrArg (B ·) (P.isLimit_low.oper (isMonic_at (Q := x.F.low) (natCast_mem _ k) ε).rem)).mpr (rems (m, k, ε))) (Class.bot _)) fun κ _ k p => ?_
  obtain ⟨𝒴, hy, sy⟩ := x.F.exists_isLimit x.F.low.poly (fun _ => P.frame.move g) fun _ => rfl
  obtain ⟨𝒥, hj, j⟩ := exists_kron r.kron hy P.isLimit_low
  obtain ⟨b, cb, st⟩ := named.exists_basis hy
  refine exists_corrects (Q := x.F.low) j (uniformiser unit hy) st (cb.on r.on_b) (sy ▸ r.le) (P.sites_frame ▸ d) (le_adjoin _ B _ (cb.graph ▸ basis))
    (fun a => ?_) p fun i _ _ => SameBlock.le (i := i.2)
  have fits := (f (Finite.equivFin κ a)).along (F := x.F) fun _ s => s.add (((Width.Linear.short (Q := x.F.low)).mul _).mono (.of_forall fun _ => (mul_comm ..).le))
  refine ⟨_, fits, fun _ h => h.hasMap (fun e m => le_adjoin _ B _ ?_) (fun s => le_adjoin _ B _ ?_) fun κ _ s => ?_⟩
  · obtain rfl | rfl := List.mem_pair.1 m
    exacts [(congrArg (B ·) (graph_graded hj (fits.pow X_mem_powerRing).graded)).mpr (slides _).1,
      (congrArg (B ·) (graph_graded hj (fits.zero.pow X_mem_powerRing).graded)).mpr (slides _).2]
  · exact Class.HasMap.image ((congrArg (B ·) (hy.oper (.jet .zero (x.F.low.len s)))).mpr (cuts s)) (Class.top _)
  · rw [kernelAt_move (t := (uniformiser unit hy).val) P.isLimit_low hy (equation_mem x.F unit)]
    exact SubField.perm_mem _ g (by simpa using! kernelAt_adjoin (κ := κ) P.low.toActs B (equation x.F c) 1 s)

end Smooth

theorem smooths [Q.Saturated] [Q.Interpolation] [HasCopies L] [Φ.Bounds] (h : ∀ D, Nonempty (Plain Φ D)) : HasSmoothedDerivatives Φ where
  smoothed Λ D k p copy d := by
    let D' : Shape W := { D with
      sources := D.sources ∪ Λ.long.sites, countable := D.countable.union Λ.long.finite.countable
      apart := by have := D.apart; simp at this d ⊢; simp [this, d] }
    obtain ⟨R, r, o, h⟩ := Smooth.smoothed (Λ := Λ) (h D').some Set.subset_union_right p copy
    exact ⟨R, r, o, h.mono fun x h P c e u => (h P c e u).map fun m => ⟨m.U, fun a => On.mono (m.off a) (Set.compl_subset_compl.2 Set.subset_union_left),
      m.lifts, m.image_step, m.image_polys, fun s _ _ _ _ h => m.bound s fun a n => (h a n).imp_left fun o =>
        On.mono o (Set.union_subset_union_right _ Set.subset_union_left)⟩⟩
  traceless A := have ⟨B, p, l, h⟩ := Smooth.traceless (Φ := Φ) A; ⟨B, p, l, h.mono fun _ h P B c e u m => h B m P c e u⟩

end RankTwoForms.Integers.Series
