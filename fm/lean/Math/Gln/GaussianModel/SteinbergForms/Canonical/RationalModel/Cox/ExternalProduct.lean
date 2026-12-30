import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.RingExtension
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.ApproximateIsomorphism
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.BoundedMaps

namespace SteinbergForms.Lifting.Field

open GaussianFoundations GaussianFoundations.Galois Maass Nets Function
open RankTwoForms (ValuedField)
open RankTwoForms.ValuedField (ball act_comp)
open Maass.Reduction.ValuationRanks.Valuations (diag)

noncomputable section

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {U : Set Site}

set_option linter.unusedSectionVars false

structure IsPlain (U : Set Site) {A : Nets (Fin 2) n} (P : A.Parts) {d : (Fin 2 → ℕ) → ℕ} (R : Lifting.Rep K A.degrees (Fin <| d ·)) : Prop where
  integral {a b : Fin 2 → ℕ} {s : A.B} : s ∈ A.hom a b → (R.act a b s).act (ball 0) ≤ ball 0
  lies {a b : Fin 2 → ℕ} {s : A.B} : s ∈ A.hom a b → On U (R.act a b s).graph
  scalar : ∃ δ > 0, ∀ a, R.act a a P.ϖ = (ValuedField.scalarMap δ).comp (R.act a a 1)

theorem IsPlain.adic {A : Nets (Fin 2) n} {P : A.Parts} {d : (Fin 2 → ℕ) → ℕ} {R : Lifting.Rep K A.degrees (Fin <| d ·)} (h : IsPlain U P R) : R.IsAdic fun _ : Unit => P :=
  ⟨⟨fun _ => h.scalar.imp fun _ k => ⟨k.1, by simp [k.2, act_comp, ValuedField.act_scalarMap]⟩⟩, h.integral⟩

theorem exists_biadditive {A : Bool → Nets (Fin 2) n} {M : Type} [AddCommGroup M] (f : (A true).B →+ (A false).B →+ M) :
    ∃ g : (Nets.pi A).B →+ M, ∀ s, g (pi.pure A s) = f (s true) (s false) := by
  have swap (r : ℚ) (s t) : f s (r • t) = f (r • s) t := by
    obtain ⟨s, rfl⟩ : ∃ x, (r.den : ℚ) • x = s := ⟨_, smul_inv_smul₀ (by simp) s⟩
    rw [smul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    simp only [Rat.den_mul_eq_num, Rat.mul_den_eq_num, Int.cast_smul_eq_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]
  refine ⟨PiTensorProduct.liftAddHom (R := ℚ) (s := fun c => (A c).B) (fun x => f (x.1 • x.2 true) (x.2 false)) ?_ (by simp) ?_ (by simp [add_smul]) ?_,
    fun s => congrArg (f · (s false)) (one_smul ℚ (s true))⟩
  · rintro _ _ (_ | _) e <;> simp [e]
  · rintro _ _ _ (_ | _) _ _ <;> simp
  · rintro _ _ _ (_ | _) _ <;> simp [swap, smul_smul, mul_comm]

theorem boxMap_le {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    {f : K.Map α β} {g : K.Map α' β'} (h : f.act (ball 0) ≤ ball 0) (k : g.act (ball 0) ≤ ball 0) : (boxMap f g).act (ball 0) ≤ ball 0 := by
  obtain ⟨⟨f, rfl, -⟩, g, rfl, -⟩ := And.intro (exists_matMap _ h) (exists_matMap _ k)
  convert matMap_le fun (x : α × α') (y : β × β') => f x.1 y.1 * g x.2 y.2
  ext v y; simp [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_apply, ← Finset.sum_apply (), ← map_sum]

variable {A C : Bool → Nets (Fin 2) n} {P : ∀ c, (A c).Parts} {T : ∀ c, (C c).Parts} {d : Bool → (Fin 2 → ℕ) → ℕ} {R : ∀ c, Lifting.Rep K (A c).degrees (Fin <| d c ·)}
  {R' : ∀ c, Lifting.Rep K (C c).degrees (Fin <| d c ·)}

variable (K A d) in
abbrev BoxRep := Lifting.Rep K (Nets.pi A).degrees fun a => Fin (d true (curry a true)) × Fin (d false (curry a false))

variable (R) in
def IsBox (ρ : BoxRep K A d) : Prop := ∀ ⦃a b⦄ ⦃s : ∀ c, (A c).B⦄, (∀ c, s c ∈ (A c).hom (curry a c) (curry b c)) →
  ρ.act a b (pi.pure A s) = boxMap ((R true).act _ _ (s true)) ((R false).act _ _ (s false))

theorem _root_.SteinbergForms.Lifting.Rep.act_nought {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] (R : Lifting.Rep K A σ) (a b) :
    R.act a b 0 = 0 := by simpa using R.act_add (a := a) (b := b) (zero_mem _) (zero_mem _)

theorem IsBox.adic {U : Bool → Set Site} {ρ} (pure : IsBox R ρ) (h : ∀ c, IsPlain (U c) (P c) (R c)) : ρ.IsAdic fun c => pi.parts (P c) := by
  refine ⟨⟨fun i => (h i).scalar.imp fun δ k => ⟨k.1, fun a M => ?_⟩⟩, fun x => ?_⟩
  · rw [← ValuedField.act_scalarMap, ← act_comp]; refine le_of_eq (congrArg (Lin.Map.act · M) ?_)
    refine (pure (s := Pi.mulSingle i (P i).ϖ) fun c => ?_).trans (.trans ?_ (congrArg _ (pure (s := 1) (A · |>.degrees.one_mem _))).symm)
    · obtain rfl | z := eq_or_ne c i; exacts [by simpa using! (P c).pow_hom 1 _, by simpa [z] using! (A c).degrees.one_mem _]
    replace k := k.2
    simp only [← Filling.FilledFibreForms.diag_scalarMap (ι := Fin _), ← Filling.FilledFibreForms.diag_scalarMap (ι := Fin _ × Fin _)] at k ⊢
    cases i <;> ext v z <;> simp [k, Maass.Reduction.ValuationRanks.Valuations.diag_apply]
    exact (apply_comm (g := (R true).act (curry a true) (curry a true) 1) (Filling.on_scalarMap (L := K) (ι := Unit) ∅ δ) (by simp)
      (fun _ p => (R false).act (curry a false) (curry a false) 1 (fun q => v (p, q)) z.2) () z.1).symm
  · exact induction_pure true x (by simp [Rep.act_nought]) (fun _ _ x y p q => by rw [ρ.act_add x y]; exact (ValuedField.act_add_le ..).trans (sup_le p q))
      fun s x => by rw [pure x]; exact boxMap_le ((h _).integral (x _)) ((h _).integral (x _))

theorem exists_box {U : Bool → Set Site} (h : ∀ c, IsPlain (U c) (P c) (R c)) (apart : Disjoint (U true) (U false)) : ∃ ρ, IsBox R ρ := by
  choose m e _ using fun c a b => exists_additive ((A c).hom a b) ((R c).act a b ·) fun s t => (R c).act_add s.2 t.2
  choose g eq using fun a b : Bool × Fin 2 → ℕ => exists_biadditive (A := A) (.mk' (fun s => .mk' (fun t =>
    boxMap (m true (curry a true) (curry b true) s) (m false (curry a false) (curry b false) t)) fun _ _ => by ext; simp [← Pi.add_def]) fun _ _ => by ext; simp)
  have pure ⦃a b⦄ ⦃s : ∀ c, (A c).B⦄ (k : ∀ c, s c ∈ (A c).hom (curry a c) (curry b c)) :=
    (eq a b s).trans (congrArg₂ boxMap (e true _ _ ⟨_, k true⟩) (e false _ _ ⟨_, k false⟩))
  dsimp only at pure
  refine ⟨⟨(g · · ·), fun _ _ => map_add .., fun {a b c s t} x y => ?_⟩, pure⟩
  refine induction_pure true x (by simp) (fun _ _ _ _ p q => by ext; simp [add_mul, p, q]) fun s x =>
    induction_pure true y (by simp) (fun _ _ _ _ p q => by ext; simp [mul_add, p, q]) fun t y => ?_
  rw [← map_mul, pure x, pure y, pure (s := s * t) fun c => (A c).degrees.mul_mem (x c) (y c)]
  ext v z
  simp only [Pi.mul_apply, (R _).act_mul (x _) (y _), Lin.Map.comp_apply, boxMap_apply, ← apply_comm ((h true).lies (y true)) (On.compl ((h false).lies (x false)) apart)]

namespace IsBox

variable {ρ : BoxRep K A d} {ρ' : BoxRep K C d} (h : IsBox R ρ)

include h

theorem nonempty_extends (k : IsBox R' ρ') (f : ∀ c, (R c).Extends (fun _ : Unit => P c) (fun _ => T c) (R' c)) :
    Nonempty (ρ.Extends (fun c => pi.parts (P c)) (fun c => pi.parts (T c)) ρ') := by
  obtain ⟨φ, single⟩ : ∃ φ : (Nets.pi A).B →ₐ[ℚ] (Nets.pi C).B, ∀ c s, φ (pi.single A c s) = pi.single C c ((f c).φ s) :=
    ⟨pi.lift (fun c => (pi.single C c).comp (f c).φ.toRatAlgHom) fun _ _ z _ _ => pi.single_comm z .., fun _ _ => pi.lift_single ..⟩
  have two {A : Bool → Nets (Fin 2) n} (s) : pi.pure A s = pi.single A true (s true) * pi.single A false (s false) := by
    rw [pi.single_eq, pi.single_eq, ← map_mul]; congr 1; ext (_ | _) <;> simp
  have pure (s) : φ (pi.pure A s) = pi.pure C fun c => (f c).φ (s c) := by simp only [two, map_mul, single]
  have zero {c s} (m : s ∈ (C c).sec 0) : pi.single C c s ∈ (Nets.pi C).sec 0 := by simpa using pi.single_mem m
  have span {X Y s} (l : ∀ s ∈ X, (fun c => (f c).φ (s c)) ∈ Y) (m : s ∈ Submodule.span ℚ (pi.pure A '' X)) : φ s ∈ Submodule.span ℚ (pi.pure C '' Y) :=
    Submodule.span_mono (by rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact ⟨_, l s m, (pure s).symm⟩) (Submodule.apply_mem_span_image_of_mem_span φ.toLinearMap m)
  refine ⟨φ, span fun _ m c => (f c).mem (m c), fun k i => ((f k.1).w k.2 i).map (pi.single C k.1).toMonoidHom, fun k i => ?_, fun k i j => ⟨((f _).comm ..).1.map _, ?_⟩,
    fun _ _ => ⟨zero ((f _).w_mem ..).1, zero ((f _).w_mem ..).2⟩, fun c => ((f c).ϖ ()).elim fun r e => ⟨_, zero e.1, by simp [single, e.2]⟩,
    span fun _ m => ⟨fun c => (f c).mem (m.1 c), (f _).ideal (i := ()) m.2⟩, fun {a b _} m => ?_⟩
  · simp [pi.x_eq, single, ← (f _).ratio]
  · simpa [pi.x_eq, single] using ((f k.1).comm k.2 i j).2.map (pi.single C k.1)
  refine (induction_pure (p := fun s => φ s ∈ (Nets.pi C).hom a b ∧ ρ'.act a b (φ s) = ρ.act a b s) true m (by simp [Rep.act_nought]) (fun s t x y p q => ?_) fun s mem => ?_).2
  · rw [map_add, ρ'.act_add p.1 q.1, ρ.act_add x y, p.2, q.2]; exact ⟨add_mem p.1 q.1, rfl⟩
  · have x (c) := (f c).mem_hom (mem c)
    rw [pure, h mem, k x, (f _).act_eq (mem _), (f _).act_eq (mem _)]; exact ⟨pure_mem_hom x, rfl⟩

theorem stable {U : Bool → Set Site} (plain : ∀ c, IsPlain (U c) (P c) (R c)) {X Y} (x : (R true).Stable X) (y : (R false).Stable Y)
    (o : ∀ a, On (U false)ᶜ (X a)) (o' : ∀ a, On (U true)ᶜ (Y a)) {W : K.Sub Unit} (w : On (U true ∪ U false)ᶜ W) :
    ρ.Stable fun a => box (X (curry a true)) (Y (curry a false)) ⊓ W.pow _ := by
  refine ⟨fun {a b s v} m k => ?_, fun {a v} k => ?_⟩
  · refine induction_pure true m (by simp [Rep.act_nought]) (fun _ _ p q a b => by rw [ρ.act_add p q]; exact add_mem a b) fun s m => ?_
    have l (c) := (plain c).lies (m c)
    rw [h m]
    refine ⟨mem_box.2 ?_, Lin.Sub.mem_pow.2 (apply_mem_off w (by rw [compl_compl]; exact on_boxMap (On.inl (l true)) (On.inr (l false))) (v := fun _ => v) (Lin.Sub.mem_pow.1 k.2))⟩
    simp only [boxMap_apply]
    exact ⟨fun q => x.mem (m _) (apply_mem_off (o _) (by simpa using l false) (mem_box.1 k.1).1 q),
      apply_mem_off (o' _) (by simpa using l true) fun p => y.mem (m _) ((mem_box.1 k.1).2 p)⟩
  · rw [← map_one (pi.pure A), h (s := 1) (A · |>.degrees.one_mem _)]
    ext z; simp [y.one ((mem_box.1 k.1).2 _), x.one ((mem_box.1 k.1).1 _)]

end IsBox

end

end SteinbergForms.Lifting.Field
