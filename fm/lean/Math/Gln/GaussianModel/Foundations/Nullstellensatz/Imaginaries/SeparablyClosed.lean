import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.TwoImitations
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.CompactInvariants
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.AlgebraicCode

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Set MeasureTheory Spectral Hide

variable {V V' : ℕ → Type} {K L N K' L' Ω : Lin} [Tensor K] {D : TypeOverField K (SumIndex V V) → ℝ}

theorem in_pi [Ranked N] {J : Type} {w : Label N (J → ℝ)} {P : Class N} (c : P.Closed) (h : ∀ a, (w.map (· a)).In P) : w.In P :=
  w.in_of_generators (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm c (by
    rintro _ ⟨_, ⟨a, rfl⟩, W, m, rfl⟩
    exact ⟨w.map_apply m ▸ h a W, show P (w ((· a) ⁻¹' Wᶜ)) from w.map_apply m.compl ▸ h a Wᶜ⟩)

theorem measurable_rename (f : ∀ n, V n → V' n) : Measurable (TermValueList.rename f) := .of_eval fun _ => measurable_pi_apply _

variable [Spectral]

section
variable [Sited N] [Complete N] {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop} (mD : Measurable D)

variable (i) in
def distance (A A' : Family V N) : Label N ℝ := (spec i ((Family.ofEmb i.toEmb).join (A.join A'))).map D mD

theorem exists_distances (h : IsModule i @𝒜) {J : Type} (A : J → Family V N) (m : ∀ a n x, 𝒜 (A a n x)) :
    ∃ U : Label N (J → J → ℝ), (∀ a b, U.map (· a b) = distance i mD (A a) (A b)) ∧ ∀ p : _ → Prop, Measurable p →
      (∀ (E : Extension K) (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → E.Ω.Sub ι), Realises ∅ @𝒜 @φ → (∀ {ι : Type} [Finite ι] (X : K.Sub ι), E.j X = φ (i X)) →
        p fun a b => onPair D E.j (fun n x => φ (A a n x)) fun n x => φ (A b n x)) → ∀ᵐ t ∂U.law, p t := by
  let B := (Family.ofEmb i.toEmb).join (many A)
  have mB n : ∀ x, 𝒜 (B n x) := Sum.rec h.scalar fun _ => m ..
  have mf : Measurable fun θ (a b : J) => D (two (.id K) a b θ) := .of_eval fun _ => .of_eval fun _ => mD.comp (measurable_rename _)
  have point (Ω : Lin) [Tensor Ω] [Complete Ω] {φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι} (r : Realises ∅ @𝒜 @φ) :
      ∃ j : SitedFieldEmbedding K Ω, (∀ {ι : Type} [Finite ι] (X : K.Sub ι), j X = φ (i X)) ∧ ∀ {V} (C : Family V N),
        Family.type (fun n a => φ ((Family.ofEmb i.toEmb).join C n a)) = typeOver j fun n a => φ (C n a) :=
    (exists_fEmb_of_point r i h.scalar).imp fun j e => ⟨e, fun C => congrArg _ (funext₂ fun n => Sum.rec (fun X => (e X).symm) fun _ => rfl)⟩
  have pair {Ω : Lin} [Tensor Ω] (φ : ∀ {ι : Type} [Finite ι], N.Sub ι → Ω.Sub ι) a b : two (.id K) a b (Family.type fun n x => φ (B n x)) =
      Family.type fun n x => φ ((Family.ofEmb i.toEmb).join ((A a).join (A b)) n x) := by
    rw [two, TermValueList.restrict, Family.rename_type]; congr 1; funext n x; rcases x with _ | _ | _ <;> rfl
  refine ⟨(spec i B).map _ mf, fun a b => Label.ext fun W w => ?_, fun p mp k => ?_⟩
  · have mA n : ∀ x, 𝒜 ((Family.ofEmb i.toEmb).join ((A a).join (A b)) n x) := Sum.rec h.scalar (Sum.rec (m a n) (m b n))
    have w' : MeasurableSet ((fun θ => D (two (.id K) a b θ)) ⁻¹' W) := measurable_rename _ (mD w)
    rw [Label.map_map, distance, Label.map_apply _ w, Label.map_apply _ w]
    exact (Spectral.le h mB mA w' (mD w) fun Ω _ _ φ _ => by simp [pair @φ]).antisymm (Spectral.le h mA mB (mD w) w' fun Ω _ _ φ _ => by simp [pair @φ])
  have w := measurableSet_setOfPred.2 mp.not
  rw [ae_iff, ← Label.eq_bot_iff _ w, Label.map_apply _ w, ← le_bot_iff, ← (spec i B).empty]
  refine Spectral.le h mB mB (mf w) .empty fun Ω _ _ φ r n => n ?_
  obtain ⟨j, e, t⟩ := point Ω r
  convert k ⟨Ω, j⟩ @φ r e using 3 with a b
  exact congrArg D ((congrArg _ (t _)).trans (two_many (.id K) j (fun a n x => φ (A a n x)) a b))

end

variable [Tensor L] [Complete L] [Tensor K'] [Complete K'] [Tensor L'] [Complete L'] [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding K L} {d : SitedFieldEmbedding K K'}

theorem ImitationPair.le_zero (t : ImitationPair j d) (p : (⊤ : SubField K).HasPackings) {B : Family V L} (h : IsCompactInvariant (typeOver j B) D) (mD : Measurable D)
    (m' : SitedFieldEmbedding K' L') {m : SitedFieldEmbedding K' Ω} (cl : IsClosure m.range m.range) {s : ℕ → SitedFieldEmbedding L' Ω} (e : ∀ k, (s k).comp m' = m) {B' : Family V L'}
    (dense : IsDense (typeOver j B) D (m.comp d) fun k => B'.image (s k)) (a b) : onPair D (m.comp d) (B'.image (s a)) (B'.image (s b)) ≤ 0 := by
  let A : ℕ ⊕ Bool → Family V (Hide t.u Ω) := Sum.elim (fun k => (B'.image (s k)).image (scalar Ω t.u)) fun b => B.image ((map m).comp (t.α b))
  have mod := t.isModule m p
  have mA : ∀ a n x, t.Member m (A a n x) := Sum.rec (fun _ _ _ => .inl ⟨_, rfl⟩) fun b _ _ => .inr ⟨b, _, rfl⟩
  have mA₂ a b n : ∀ x, t.Member m ((Family.ofEmb ((map m).comp ((scalar K' t.u).comp d)).toEmb).join ((A a).join (A b)) n x) :=
    Sum.rec mod.scalar (Sum.rec (mA a n) (mA b n))
  obtain ⟨U, eU, ae⟩ := exists_distances mD mod A mA
  replace ae (q : _ → Prop) (mq : Measurable q) (k : ∀ (E : Extension Ω) (C : ℕ ⊕ Bool → Family V E.Ω), (∀ a, typeOver (E.j.comp (m.comp d)) (C a) = typeOver j B) →
      (∀ k, C (.inl k) = (B'.image (s k)).image E.j) → q fun a b => onPair D (E.j.comp (m.comp d)) (C a) (C b)) := ae q mq fun E φ r i => by
    obtain ⟨σ, x⟩ := exists_fEmb_of_point r (scalar Ω t.u) fun _ => .inl ⟨_, rfl⟩
    have ej : E.j = σ.comp (m.comp d) := by ext1; simp [i, x]
    have old k : (fun n x => φ (A (.inl k) n x)) = (B'.image (s k)).image σ := funext₂ fun _ _ => (x _).symm
    refine ej ▸ k ⟨E.Ω, σ⟩ (fun a n x => φ (A a n x)) (Sum.rec (fun k => ?_) fun b => ?_) old
    · dsimp only; rw [old, typeOver_image, dense.type]
    obtain ⟨τ, y⟩ := exists_fEmb_of_point r ((map m).comp (t.α b)) fun _ => .inr ⟨b, _, rfl⟩
    exact .trans (congrArg₂ _ (by ext1; simp [x, y, t.const]) (funext₂ fun _ _ => (y _).symm)) (typeOver_image τ j B)
  have on b : ((U.image out).map fun x k => x (.inl k) (.inr b)).In (On (t.R b)) := in_pi (On.closed _) fun k W => by
    rw [Label.map_map, ← Label.image_map, eU]
    have x := ((Spectral.mem (F := actingOn (t.R b)) mod (mA₂ (.inl k) (.inr b)) (fun _ _ X => by simpa using acts_scalar.mem (empty_subset _) _) fun n =>
      Sum.rec (fun X => by simpa using acts_scalar.mem (empty_subset _) _) (Sum.rec (fun _ => acts_scalar.mem (empty_subset _) _)
        fun _ => ((t.acts b).map m).mem .rfl _)).map (k := mD)) W
    exact on_space (t.acts b).1 x (((Spectral.on_empty mod (mA₂ (.inl k) (.inr b))).map (k := mD)) W)
  have net ε (e0 : 0 < ε) b : ∃ N, ∀ᵐ x ∂U.law, ∃ k < N, x (.inl k) (.inr b) ≤ ε :=
    (dense.net ε e0).imp fun N k => ae _ (by fun_prop) fun E C c old => by simpa only [old] using k E _ (c (.inr b))
  have code : Code m.range (U.image out) (fun x k => x (.inl k) (.inr false)) (fun x k => x (.inl k) (.inr true)) (· (.inr true) (.inr false)) (t.R true) := by
    refine ⟨by fun_prop, by fun_prop, by fun_prop, (on false).subset t.disjoint.subset_compl_left, on true, fun W => ?_, ae _ (by fun_prop) fun E C c _ k => ?_,
      (net · · true), ?_⟩
    · rw [← Label.image_map, eU]
      obtain ⟨X, -, x⟩ := ((Spectral.mem (F := (map m).range) mod (mA₂ (.inr true) (.inr false)) (fun _ _ _ => SitedFieldEmbedding.range_self ..) fun n x => by
        rcases x with _ | _ | _ <;> exact (map m).range_self _).map (k := mD)) W
      exact ⟨out X, trivial, (out_map m X).symm.trans (congrArg (out ·) x)⟩
    · have tri a b k := h.triangle ⟨E.Ω, E.j.comp (m.comp d)⟩ (c a) (c b) (c k)
      have := h.symm ⟨E.Ω, E.j.comp (m.comp d)⟩ (c (.inl k)) (c (.inr true))
      dsimp only at tri this ⊢
      exact abs_le.2 ⟨by linarith [tri (.inr true) (.inl k) (.inr false)], by linarith [tri (.inl k) (.inr true) (.inr false)]⟩
    rintro k W _ w ⟨Z, -, rfl⟩
    suffices ∃ Y, ∀ k, out (U {x | x (.inl k) (.inr false) ∈ W}) = s k Y from this.elim fun Y y =>
      have q k : dist (out (U {x | x (.inl k) (.inr false) ∈ W})) (m Z) = dist Y (m' Z) := by rw [y, ← e k]; simp
      (q k).trans (q 0).symm
    refine ⟨out (distance ((map m').comp ((scalar K' t.u).comp d)) mD (B'.image (scalar L' t.u)) (B.image ((map m').comp (t.α false))) W), fun k => ?_⟩
    have mm {ι : Type} [Finite ι] (X : (Hide t.u K').Sub ι) : map (s k) (map m' X) = map m X := out.eq_iff.1 (by simp [← e k])
    have ei : (map (s k)).comp ((map m').comp ((scalar K' t.u).comp d)) = (map m).comp ((scalar K' t.u).comp d) := SitedFieldEmbedding.ext fun _ _ _ => mm _
    refine (congrArg (out ·) ((U.map_apply (f := (· (.inl k) (.inr false))) (m := by fun_prop) w).symm.trans ?_)).trans (out_map ..)
    rw [eU, distance, distance, Label.map_apply _ w, Label.map_apply _ w, ← Label.image_apply,
      Spectral.image (𝒜' := t.Member m) (map (s k)) (t.isModule m' p) _ (ei ▸ mod), ei]
    · congr 2; funext n x; rcases x with _ | _ | _ <;> simp [A, mm]; rw [← e k]; rfl
    · rintro n (_ | _ | _); exacts [.inl ⟨_, by simp; rfl⟩, .inl ⟨_, (map_scalar ..).symm⟩, .inr ⟨_, _, (mm _).symm⟩]
    · exact fun n => Sum.rec (t.isModule m' p).scalar (Sum.rec (fun _ => .inl ⟨_, rfl⟩) fun _ => .inr ⟨_, _, rfl⟩)
  refine le_of_forall_pos_le_add fun ε e0 => ?_
  obtain ⟨N, near⟩ := net _ (half_pos e0) false
  have tri := ae (fun x => onPair D (m.comp d) (B'.image (s a)) (B'.image (s b)) ≤ x (.inl a) (.inr false) + x (.inl b) (.inr false)) (by fun_prop) fun E C c old => by
    rw [← onPair_image E.j, ← old, ← old]
    exact (h.triangle ⟨E.Ω, E.j.comp (m.comp d)⟩ (c _) (c (.inr false)) (c _)).trans_eq (congrArg _ (h.symm ⟨E.Ω, E.j.comp (m.comp d)⟩ (c _) (c _)))
  have pm : m.range.HasPackings := fun ι _ _ => let ⟨Φ, x, _⟩ := p ι; ⟨_, x.hom (m.comp d).toHom, m.range_self _⟩
  obtain ⟨x, same, ⟨k, -, l⟩, tri⟩ := ((ae_all_iff.2 (code.ae_eq pm cl)).and (near.and tri)).exists
  linarith [same a, same b, same k]

omit [Spectral] in
theorem isClosure_range [Complete K] (rich : Rich K) (h : SeparablyClosed K) (m : SitedFieldEmbedding K Ω) : IsClosure m.range m.range := by
  refine ⟨SubField.Splits.isGaloisExt ⟨le_rfl, fun _ l _ => l⟩ (rich.packings.image m), fun Ω' _ _ σ F g ι _ X x => ?_⟩
  obtain ⟨i, e⟩ := F.incl.exists_lift (σ.comp m) fun _ _ X => F.range_incl.ge (g.le ⟨_, m.range_self X, rfl⟩)
  obtain ⟨X, rfl⟩ := F.exists_incl x
  obtain ⟨X, rfl⟩ := h ⟨F.lin, i⟩ (by
    convert (isGaloisExt_iff.1 g).2; ext _ _ Y; simp [← F.incl.eq_iff, e]) X
  exact ⟨_, m.range_self X, (e X).symm⟩

theorem eq_zero [FlatTheory] (sep : UltraproductSeparablyClosed) [Complete K] (rich : Rich K) (cl : SeparablyClosed K) {B : Family V L} (f : Flat j B)
    (h : IsCompactInvariant (typeOver j B) D) {π} (m : π ∈ pairTypes (typeOver j B)) : D π = 0 := by
  obtain ⟨D', mD, eD, h⟩ := exists_measurable_invariant h
  rw [← eD m]
  obtain ⟨E, C, a, b, dense, rfl⟩ := exists_dense h m
  let F := j.range ⊔ B.field
  obtain ⟨i, ei⟩ := F.incl.exists_lift j fun _ _ X => F.range_incl.ge (SubField.sup_left (j.range_self X))
  choose A eA using fun n a => F.exists_incl (SubField.sup_right (B.mem_field n a))
  have ej : F.incl.comp i = j := SitedFieldEmbedding.ext fun _ _ => ei
  choose σ hK hB using fun k => exists_partialFieldEmb_over (dense.type k).symm
  rw [← show typeOver i A = typeOver j B from (typeOver_image F.incl ..).symm.trans (congrArg₂ _ ej (funext₂ eA))] at h dense
  obtain ⟨R, c, inf, twins⟩ := exists_imitationPair
  obtain ⟨I, 𝒰, _, K', _, _, Λ, _, ⟨e⟩⟩ := FlatTheory.imitation (FlatTheory.generated (j := i) F.incl (B := B) (by rwa [ej]) fun _ X => by rw [ej]; exact F.incl_mem X) c inf
  obtain ⟨L', _, _, Λ₁, _⟩ := exists_fUltra 𝒰 fun _ => F.lin
  obtain ⟨Ω, _, _, Λ₂, _⟩ := exists_fUltra 𝒰 fun _ => E.Ω
  let s k := Λ₁.fEmb Λ₂ fun _ => (σ k).toSitedFieldEmbedding
  have e₁ : (Λ.fEmb Λ₂ fun _ => E.j).comp Λ.diagonal = Λ₂.diagonal.comp E.j := SitedFieldEmbedding.ext fun _ _ _ => Λ.fEmb_lim _ _ (by simp)
  have e₂ k : (Family.image Λ₁.diagonal A).image (s k) = (C k).image Λ₂.diagonal := funext₂ fun n a =>
    (Λ₁.fEmb_lim _ _ (by simp)).trans (congrArg (Λ₂.diagonal ·) ((congrArg (σ k ·) (eA n a)).trans (hB k n a)))
  have := (twins e).some.le_zero rich.packings h mD (Λ.fEmb Λ₁ fun _ => i) (isClosure_range (FlatTheory.rich Λ fun _ => rich)
    (sep 𝒰 _ (fun _ => rich) _ Λ fun _ => cl) (Λ.fEmb Λ₂ fun _ => E.j)) (s := s) (fun k => SitedFieldEmbedding.ext fun _ _ X => by
      obtain ⟨X, p, rfl⟩ := Λ.surjective X
      rw [SitedFieldEmbedding.comp_apply, Λ.fEmb_lim _ _ p, Λ.fEmb_lim _ _ p, Λ₁.fEmb_lim _ _ (supported_fEmb _ p)]
      exact congrArg _ (funext fun _ => (congrArg (σ k ·) (ei _)).trans (hK k _)))
    (B' := Family.image Λ₁.diagonal A) (by simpa only [e₁, e₂] using dense.image Λ₂.diagonal) a b
  rw [e₁, e₂, e₂, onPair_image] at this
  exact this.antisymm (nonneg h E (dense.type a) (dense.type b))

end GaussianFoundations.Nullstellensatz.Imaginaries
