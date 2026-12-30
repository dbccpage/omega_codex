import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits Function

attribute [local instance] Abelian.hasFiniteBiproducts

variable {ι 𝒜 α β γ : Type} [SmallCategory 𝒜] [Abelian 𝒜] [Finite α] [Finite β] [Finite γ]

theorem bicartesian_of_mono {W X Y Z : 𝒜} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z} (h : IsPushout t l r b) (_ : Mono t) : BicartesianSq t l r b := by
  refine ⟨.mk' h.w (fun _ _ _ e _ => (cancel_mono t).1 e) fun T u v e => ?_, h.isColimit'⟩
  have : Mono h.shortComplex.f := (mono_of_mono_fac (biprod.lift_fst t (-l)) :)
  obtain ⟨w : T ⟶ W, k : w ≫ biprod.lift t (-l) = _⟩ := h.exact_shortComplex.lift' (biprod.lift u (-v))
    (show biprod.lift u (-v) ≫ biprod.desc r b = 0 by simp [e])
  exact ⟨w, by simpa using k =≫ biprod.fst, by simpa using k =≫ biprod.snd⟩

abbrev copies (M : 𝒜) (f : α → β) : (⨁ fun _ : α => M) ⟶ ⨁ fun _ : β => M := biproduct.desc fun i => biproduct.ι (fun _ => M) (f i)

theorem mono_copies (M : 𝒜) {f : α → β} (h : Injective f) : Mono (copies M f) :=
  mono_of_mono_fac (show copies M f ≫ biproduct.desc (extend f (biproduct.ι fun _ : α => M) 0) = 𝟙 _ from
    biproduct.hom_ext' _ _ fun i => by simp [h.extend_apply])

theorem isPushout_copies (M : 𝒜) {t l : α → β} {r b : β → γ} (w : ∀ x, r (t x) = b (l x)) (i : Injective r) (j : Injective b)
    (meet : ∀ y z, r y = b z → ∃ x, t x = y) (cover : ∀ p, (∃ y, r y = p) ∨ ∃ z, b z = p) :
    IsPushout (copies M t) (copies M l) (copies M r) (copies M b) := by
  refine .mk' (biproduct.hom_ext' _ _ fun x => by simp [w]) (fun T u v e f => biproduct.hom_ext' _ _ fun p => ?_) fun T u v e => ?_
  · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := cover p
    exacts [by simpa using biproduct.ι _ y ≫= e, by simpa using biproduct.ι _ y ≫= f]
  refine ⟨biproduct.desc (extend r (biproduct.ι (fun _ => M) · ≫ u) (extend b (biproduct.ι (fun _ => M) · ≫ v) 0)),
    biproduct.hom_ext' _ _ fun y => by simp [i.extend_apply], biproduct.hom_ext' _ _ fun z => ?_⟩
  by_cases h : ∃ y, r y = b z
  · obtain ⟨y, h⟩ := h
    obtain ⟨x, rfl⟩ := meet y z h
    obtain rfl := j ((w x).symm.trans h)
    simpa [← w, i.extend_apply] using biproduct.ι _ x ≫= e
  · simp [extend_apply' _ _ _ h, j.extend_apply]

namespace Deg

variable {a b : Deg ι}

theorem le_of_hom (f : a ⟶ b) : a.val ≤ b.val := fun k => (f.deg k).symm ▸ Nat.le_add_right ..

theorem eq_id (f : a ⟶ a) : f = 𝟙 a := by ext k i; have := f.deg k; fin_cases i <;> simp <;> omega

instance [Finite ι] : Finite (a ⟶ b) :=
  .of_injective (fun f k i => (⟨f.exp k i, by have := f.deg k; fin_cases i <;> simp <;> omega⟩ : Fin (b.val k + 1)))
    fun f g e => by ext k i; exact congr(($e k i).1)

theorem injective_comp (c : Deg ι) (f : a ⟶ b) : Injective fun g : c ⟶ a => g ≫ f := fun _ _ e => hom_ext (add_right_cancel congr(Hom.exp $e))

theorem exists_div [DecidableEq ι] {a b : ι → ℕ} {k} (e : a + Pi.single k 1 = b) {c} (y : c ⟶ mk b) (i) (h : y.exp k i ≠ 0) : ∃ z, z ≫ x e i = y := by
  obtain ⟨z, f⟩ : ∃ z, y.exp = z + (x e i).exp := le_iff_exists_add'.1 fun j n => by
    by_cases p : j = k <;> by_cases q : n = i <;> simp [p, q, Nat.one_le_iff_ne_zero, h]
  refine ⟨⟨z, fun j => ?_⟩, hom_ext f.symm⟩
  have p := y.deg j
  have q := (x e i).deg j
  simp only [f, Pi.add_apply] at p q ⊢
  omega

end Deg

variable [Finite ι]

@[reducible] def free (c : Deg ι) : 𝒜 ⥤ Deg ι ⥤ 𝒜 where
  obj M :=
    { obj a := ⨁ fun _ : c ⟶ a => M
      map f := copies M (· ≫ f)
      map_id _ := biproduct.hom_ext' _ _ fun _ => by simp
      map_comp _ _ := biproduct.hom_ext' _ _ fun _ => by simp }
  map f := ⟨fun _ => biproduct.map fun _ => f, fun _ _ _ => biproduct.hom_ext' _ _ fun _ => by simp⟩
  map_id _ := NatTrans.ext <| funext fun _ => biproduct.hom_ext' _ _ fun _ => by simp
  map_comp _ _ := NatTrans.ext <| funext fun _ => biproduct.hom_ext' _ _ fun _ => by simp

instance (c : Deg ι) : (free (𝒜 := 𝒜) c).PreservesZeroMorphisms := ⟨fun _ _ => NatTrans.ext <| funext fun _ => biproduct.hom_ext' _ _ fun _ => by simp⟩

def freeMap (c : Deg ι) : (evaluation _ 𝒜).obj c ⋙ free c ⟶ 𝟭 _ where
  app Y := show (free c).obj (Y.obj c) ⟶ Y from ⟨fun _ => biproduct.desc Y.map, fun _ _ _ => biproduct.hom_ext' _ _ fun _ => by simp⟩
  naturality Y Z f := NatTrans.ext <| funext fun a =>
    show biproduct.map (fun _ : c ⟶ a => f.app c) ≫ biproduct.desc Z.map = biproduct.desc Y.map ≫ f.app a from biproduct.hom_ext' _ _ fun _ => by simp

theorem isIso_freeMap (c : Deg ι) (Y : Deg ι ⥤ 𝒜) : IsIso (((freeMap c).app Y).app c) :=
  show IsIso (biproduct.desc fun m : c ⟶ c => Y.map m) from
    ⟨biproduct.ι (fun _ => Y.obj c) (𝟙 c), biproduct.hom_ext' _ _ fun m => by simp [Deg.eq_id m], by simp⟩

theorem isZero_free {c a : Deg ι} (h : ¬c.val ≤ a.val) (M : 𝒜) : IsZero (((free c).obj M).obj a) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun m => (h (Deg.le_of_hom m)).elim)

theorem reg_free [DecidableEq ι] {d : Deg ι} (h : d.val ≤ 1) (W) (M : 𝒜) : Reg W ((free d).obj M) := by
  intro k a b c e f _
  refine bicartesian_of_mono (isPushout_copies M (fun _ => Deg.hom_ext (add_right_comm ..)) (Deg.injective_comp ..) (Deg.injective_comp ..)
    (fun y z p => Deg.exists_div e y 0 ?_) fun p => .imp (Deg.exists_div f p 1) (Deg.exists_div f p 0) ?_) (mono_copies M (Deg.injective_comp ..))
  · have := congr(Deg.Hom.exp $p k 0)
    simp at this
    omega
  · have q := p.deg k
    have l : d.val k ≤ 1 := h k
    have : 2 ≤ c k := by simp [← e, ← f]
    dsimp at q
    omega

end SteinbergRankThree.Picard.Slices.Cubes
