import Gln.GaussianModel.Ramanujan.Stability.Milnor
import Gln.GaussianModel.Ramanujan.Stability.Sums
import Gln.GaussianModel.Ramanujan.Descent.Cone

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Filter Topology RamanujanBound RamanujanBound.Descent

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section
variable (P : ObjectProperty V) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {X Y Z : V}

theorem mem₂ : IsExt X Y Z → P X → P Z → P Y := fun ⟨_, _, _, t⟩ => P.ext_of_isTriangulatedClosed₂ _ t

theorem mem₁ : IsExt X Y Z → P Y → P Z → P X := fun ⟨_, _, _, t⟩ => P.ext_of_isTriangulatedClosed₁ _ t

theorem mem₃ : IsExt X Y Z → P X → P Y → P Z := fun ⟨_, _, _, t⟩ => P.ext_of_isTriangulatedClosed₃ _ t

theorem mem_cone (f : X ⟶ Y) : P X → P Y → P (cone f) := mem₃ P (ext_cone f)

theorem coneLE_iff_cone {μ : V → ℝ} (n : IsNorm fun E : P.FullSubcategory => μ E.obj) {A B : P.FullSubcategory} (f : A ⟶ B) (δ : ℝ) :
    ConeLE (fun E : P.FullSubcategory => μ E.obj) f δ ↔ μ (cone f.hom) ≤ δ :=
  n.coneLE_iff (C := ⟨_, mem_cone P f.hom A.2 B.2⟩) (g := ObjectProperty.homMk (toCone f.hom)) ((isTri_map_iff P.ι).1 (by exact tri_cone f.hom))

end

variable [HasCoproducts.{0} V]

theorem generated_of_retract {S : V → Prop} {A B : V} (r : Retract A B) (h : Generated S B) : Generated S A := by
  let ι := Sigma.ι fun _ : ℕ => B
  have g := Generated.sigma fun _ : ℕ => h
  refine .cone (.biprod (∐ fun _ : ℕ => B) A) g (g.iso ⟨biprod.lift
    (Sigma.desc fun n => ι n - r.r ≫ r.i ≫ ι n + n.casesOn 0 fun k => r.r ≫ r.i ≫ ι k) (Sigma.desc fun n => n.casesOn r.r fun _ => 0),
    biprod.desc (Sigma.desc fun n => ι n - r.r ≫ r.i ≫ ι n + r.r ≫ r.i ≫ ι (n + 1)) (r.i ≫ ι 0), ?_, ?_⟩)
  · ext (_ | n) <;> simp [ι]
  · ext (_ | n) <;> simp [ι]

theorem generated_of_built {S : V → Prop} {A : V} (h : Built S A) : Generated S A := by
  induction h with
  | of h => exact .of h
  | zero h => exact .zero h
  | ext t _ _ a b => exact .ext t a b
  | shift _ a => exact a.shift
  | retract r _ a => exact generated_of_retract r a

variable [HasProductsOfShape ℕ V] [HasCoproducts.{0} D] [HasProductsOfShape ℕ D]

structure Converges (P : V → Prop) (μ : V → ℝ) (B : V → Prop) : Prop where
  colimit {A : ℕ → V} {f : ∀ n, A n ⟶ A (n + 1)} {L : V} {i : ∀ n, A n ⟶ L} : (∀ n, B (A n)) → Summable (fun n => μ (cone (f n))) →
    IsHocolim f i → P L ∧ Tendsto (fun n => μ (cone (i n))) atTop (𝓝 0)
  limit {A : ℕ → V} {f : ∀ n, A (n + 1) ⟶ A n} {L : V} {p : ∀ n, L ⟶ A n} : (∀ n, B (A n)) → Summable (fun n => μ (cone (f n))) →
    IsHomotopyLimit f p → P L ∧ Tendsto (fun n => μ (cone (p n))) atTop (𝓝 0)

def IsInConeClosure (μ : V → ℝ) (B : V → Prop) (X : V) : Prop :=
  ∀ ε > 0, ∃ A, B A ∧ ((∃ f : A ⟶ X, μ (cone f) ≤ ε) ∨ ∃ f : X ⟶ A, μ (cone f) ≤ ε)

namespace Converges
variable {P P' B B' : V → Prop} {μ ν : V → ℝ} {C : ℝ}

theorem comap (h : Converges P μ B) (F : D ⥤ V) [F.CommShift ℤ] [F.IsTriangulated] [PreservesColimitsOfShape (Discrete ℕ) F]
    [PreservesLimitsOfShape (Discrete ℕ) F] (e : ∀ {X Y}, (X ≅ Y) → μ X = μ Y) :
    Converges (fun X => P (F.obj X)) (fun X => μ (F.obj X)) fun X => B (F.obj X) := by
  have e {X Y} (f : X ⟶ Y) := (e (coneMap F f)).symm
  constructor <;> intro _ _ _ _ b s t <;> simp only [e] at s ⊢
  exacts [h.colimit b s (t.map F), h.limit b s (t.map F)]

theorem sum {ι : Type*} {P B : ι → V → Prop} {μ : ι → V → ℝ} (s : Finset ι) (h : ∀ a, Converges (P a) (μ a) (B a)) (p : ∀ a X, 0 ≤ μ a X) :
    Converges (fun X => ∀ a ∈ s, P a X) (fun X => ∑ a ∈ s, μ a X) fun X => ∀ a ∈ s, B a X := by
  have k {X : ℕ → V} (u : Summable fun n => ∑ a ∈ s, μ a (X n)) (a) (m : a ∈ s) : Summable fun n => μ a (X n) :=
    u.of_nonneg_of_le (fun _ => p ..) fun n => Finset.single_le_sum (fun a _ => p a (X n)) m
  constructor <;> intro _ _ _ _ b u t
  · have c a m := (h a).colimit (b · a m) (k u a m) t
    exact ⟨fun a m => (c a m).1, by simpa using tendsto_finsetSum s fun a m => (c a m).2⟩
  · have c a m := (h a).limit (b · a m) (k u a m) t
    exact ⟨fun a m => (c a m).1, by simpa using tendsto_finsetSum s fun a m => (c a m).2⟩

theorem zero : Converges (V := V) IsZero (fun _ => 0) IsZero where
  colimit {A _ _ _} b _ t :=
    have z : IsZero (∐ A) := (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun n => (b n).eq_of_src ..)
    ⟨(IsTri.isExt t).rot.isZero z (Functor.map_isZero _ z), tendsto_const_nhds⟩
  limit {A _ _ _} b _ t :=
    have z : IsZero (∏ᶜ A) := (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun n => (b n).eq_of_tgt ..)
    ⟨(IsTri.isExt t).inv.isZero (Functor.map_isZero _ z) z, tendsto_const_nhds⟩

theorem and {ι : Type*} {Q : ι → V → Prop} (h : Converges P μ B) (k : ∀ a, Converges (Q a) (fun _ => 0) (Q a)) :
    Converges (fun X => P X ∧ ∀ a, Q a X) μ fun X => B X ∧ ∀ a, Q a X where
  colimit b s t := have c := h.colimit (fun n => (b n).1) s t; ⟨⟨c.1, fun a => ((k a).colimit (fun n => (b n).2 a) summable_zero t).1⟩, c.2⟩
  limit b s t := have c := h.limit (fun n => (b n).1) s t; ⟨⟨c.1, fun a => ((k a).limit (fun n => (b n).2 a) summable_zero t).1⟩, c.2⟩

theorem mono (h : Converges P μ B) (b : ∀ X, B' X → B X) (p : ∀ X, P X → IsInConeClosure μ B' X → P' X) : Converges P' μ B' where
  colimit {A _ _ i} k s t := have c := h.colimit (fun n => b _ (k n)) s t
    ⟨p _ c.1 fun _ e => have ⟨n, l⟩ := (c.2.eventually_le_const e).exists; ⟨A n, k n, .inl ⟨i n, l⟩⟩, c.2⟩
  limit {A _ _ i} k s t := have c := h.limit (fun n => b _ (k n)) s t
    ⟨p _ c.1 fun _ e => have ⟨n, l⟩ := (c.2.eventually_le_const e).exists; ⟨A n, k n, .inr ⟨i n, l⟩⟩, c.2⟩

variable {P : ObjectProperty V} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

theorem of_le (h : Converges P μ B) (b : ∀ X, B X → P X) (p : ∀ X, 0 ≤ μ X) (q : ∀ X, 0 ≤ ν X) {C' : ℝ}
    (l : ∀ X, P X → μ X ≤ C * ν X ∧ ν X ≤ C' * μ X) : Converges P ν B := by
  have u {X : ℕ → V} (s : Summable fun n => ν (X n)) (m : ∀ n, P (X n)) : Summable fun n => μ (X n) :=
    (s.mul_left C).of_nonneg_of_le (fun _ => p _) fun n => (l _ (m n)).1
  have v {X : ℕ → V} (s : Tendsto (fun n => μ (X n)) atTop (𝓝 0)) (m : ∀ n, P (X n)) : Tendsto (fun n => ν (X n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => q _) (fun n => (l _ (m n)).2) (by simpa using s.const_mul C')
  constructor <;> intro _ _ _ _ k s t <;> have m n := b _ (k n)
  · have c := h.colimit k (u s fun _ => mem_cone P _ (m _) (m _)) t
    exact ⟨c.1, v c.2 fun n => mem_cone P _ (m n) c.1⟩
  · have c := h.limit k (u s fun _ => mem_cone P _ (m _) (m _)) t
    exact ⟨c.1, v c.2 fun n => mem_cone P _ c.1 (m n)⟩

theorem complete {ρ : Slicing P.FullSubcategory} (N : IsNorm fun E : P.FullSubcategory => μ E.obj)
    (h : ∀ a b, ∃ B, Converges P μ B ∧ ∀ E, ρ.above a E → ρ.below b E → B E.obj) : ρ.Complete fun E => μ E.obj := by
  have u {A A' : ℕ → P.FullSubcategory} {f : ∀ n, A n ⟶ A' n} {δ : ℕ → ℝ} (s : Summable δ)
      (c : ∀ n, ConeLE (fun E : P.FullSubcategory => μ E.obj) (f n) (δ n)) : Summable fun n => μ (cone (f n).hom) :=
    s.of_nonneg_of_le (fun n => N.nonneg ⟨_, mem_cone P _ (A n).2 (A' n).2⟩) fun n => (coneLE_iff_cone P N ..).1 (c n)
  refine ⟨N, fun A f δ ⟨a, b, k⟩ s c => ?_, fun A f δ ⟨a, b, k⟩ s c => ?_⟩ <;> obtain ⟨B, h, m⟩ := h a b
  · obtain ⟨L, i, t⟩ := exists_isHocolim (A := fun n => (A n).obj) fun n => (f n).hom
    obtain ⟨p, l⟩ := h.colimit (fun n => m _ (k n).1 (k n).2) (u s c) t
    refine ⟨⟨L, p⟩, fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (t.comm n),
      fun _ e => (l.eventually_le_const e).mono fun _ l => (coneLE_iff_cone P N ..).2 l, fun E w e => ?_⟩
    obtain ⟨v, e⟩ := t.desc (fun n => (w n).hom) fun n => congr($(e n).hom)
    exact ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (e n)⟩
  · obtain ⟨L, i, t⟩ := exists_isHomotopyLimit (A := fun n => (A n).obj) fun n => (f n).hom
    obtain ⟨p, l⟩ := h.limit (fun n => m _ (k n).1 (k n).2) (u s c) t
    refine ⟨⟨L, p⟩, fun n => ObjectProperty.homMk (i n), fun n => ObjectProperty.hom_ext _ (t.comm n),
      fun _ e => (l.eventually_le_const e).mono fun _ l => (coneLE_iff_cone P N ..).2 l, fun E w e => ?_⟩
    obtain ⟨v, e⟩ := t.lift (fun n => (w n).hom) fun n => congr($(e n).hom)
    exact ⟨ObjectProperty.homMk v, fun n => ObjectProperty.hom_ext _ (e n)⟩

theorem map {P B : D → Prop} {μ : D → ℝ} (h : Converges P μ B) (F : D ⥤ V) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesLimitsOfShape (Discrete ℕ) F] (m : ∀ {X Y}, (F.obj X ≅ Y) → ν Y = μ X) :
    Converges (fun Y => ∃ X, P X ∧ Nonempty (F.obj X ≅ Y)) ν fun Y => ∃ X, B X ∧ Nonempty (F.obj X ≅ Y) := by
  have k {X X' Y Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : F.obj X ≅ Y) (b : F.obj X' ≅ Y') (c : F.map f ≫ b.hom = a.hom ≫ g) :=
    m (coneCongr a b c ≪≫ coneMap F f).symm
  constructor <;> intro A f L i b s t <;> choose X b e using b <;> replace e n := (e n).some
  · let g n := F.preimage ((e n).hom ≫ f n ≫ (e (n + 1)).inv)
    obtain ⟨M, j, u⟩ := exists_isHocolim g
    obtain ⟨p, l⟩ := h.colimit b (s.congr fun n => k (e n) (e _) (by simp [g])) u
    obtain ⟨c, w⟩ := IsTri.cone_unique (u.map F) (g' := Sigma.desc fun n => (e n).hom ≫ i n) <|
      IsTri.of_iso t (Sigma.mapIso e).symm (Sigma.mapIso e).symm (.refl _) (by ext; simp [hocolimMap, g]) (by ext; simp)
    exact ⟨⟨M, p, ⟨c⟩⟩, l.congr fun n => (k (e n) c (by simpa using Sigma.ι _ n ≫= w)).symm⟩
  · let g n := F.preimage ((e (n + 1)).hom ≫ f n ≫ (e n).inv)
    obtain ⟨M, j, u⟩ := exists_isHomotopyLimit g
    obtain ⟨p, l⟩ := h.limit b (s.congr fun n => k (e _) (e n) (by simp [g])) u
    obtain ⟨c, w⟩ := IsTri.cocone_unique (u.map F) (f' := Pi.lift fun n => i n ≫ (e n).inv) <|
      IsTri.of_iso t (.refl _) (Pi.mapIso e).symm (Pi.mapIso e).symm (by ext; simp) (by ext; simp [holimMap, g])
    exact ⟨⟨M, p, ⟨c⟩⟩, l.congr fun n => (k c (e n) (by simpa using (w =≫ (Pi.π _ n ≫ (e n).hom)).symm)).symm⟩

end Converges
end FormsAsCovers.Shear
