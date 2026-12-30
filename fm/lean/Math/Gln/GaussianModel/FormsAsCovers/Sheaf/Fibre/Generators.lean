import Gln.GaussianModel.FormsAsCovers.Sheaf.Fibre.ScalarSpan

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound
open NullSerreQuotient (Q)

variable {K K' C S : Type*} [Category K] [Category K'] [Category C] (J : K ⥤ C) {X X' : C} {E : K' ⥤ C} {ε : ℝ}

structure Gen (X : C) where
  U : C
  A : K
  u : U ⟶ X
  ρ : U ⟶ J.obj A

variable {J}

def Gen.Maps (a : Gen J X) (b : Gen J X') (s : X ⟶ X') : Prop := ∃ w v, w ≫ b.u = a.u ≫ s ∧ w ≫ b.ρ = a.ρ ≫ J.map v

variable [Abelian C] [SemiLength C]

def Gen.size (a : Gen J X) : ℝ := 2 * len a.U - len (J.obj a.A)

theorem exc_epi_comp_right {U V Y : C} (u : U ⟶ X) (e : V ⟶ Y) [Epi e] (j) : exc u (e ≫ j) = exc u j := by rw [exc, Category.assoc, rank_epi_comp, exc]

theorem exc_epi_comp_left {U V Y : C} (u : U ⟶ X) (e : V ⟶ Y) [Epi e] (j) : exc (e ≫ j) u = exc j u := by
  linarith [rank_add_exc_comm (e ≫ j) u, rank_add_exc_comm j u, exc_epi_comp_right u e j, rank_epi_comp e j]

theorem exc_comp_mono {U V : C} (j : U ⟶ X) (h : V ⟶ X) (m : X ⟶ X') [Mono m] : exc (j ≫ m) (h ≫ m) = exc j h := by
  have := rank_desc (j ≫ m) (h ≫ m)
  rw [show biprod.desc _ _ = biprod.desc j h ≫ m by ext <;> simp, rank_comp_mono, rank_comp_mono, rank_desc] at this
  linarith

variable (act : S → (E ⟶ E)) (y : S) (is : ∀ A, Gen J (E.obj A) → Prop)

structure Gens (ε : ℝ) : Prop where
  epi {A a} : is A a → Epi a.ρ
  desc {A a Z} (g : _ ⟶ Z) : is A a → a.u ≫ g = 0 → ∃ φ, a.ρ ≫ φ = a.u ≫ (act y).app A ≫ g
  sum {A B D} (f : A ⟶ D) (f' : B ⟶ D) {a b} : is A a → is B b → ∃ c, is D c ∧ len c.U ≤ rank c.u + ε ∧ a.Maps c (E.map f) ∧ b.Maps c (E.map f') ∧
    ∀ {Z} (g : _ ⟶ Z), rank (c.u ≫ g) ≤ rank ((a.u ≫ E.map f) ≫ g) + rank ((b.u ≫ E.map f') ≫ g)
  ex {A Y Z θ} (j : Y ⟶ E.obj A) (k : Z ⟶ E.obj A) : Mono j → (∀ f, exc k (j ≫ (act f).app A) ≤ θ) →
    ∃ a, is A a ∧ len a.U ≤ rank a.u + ε ∧ exc k a.u ≤ θ + ε ∧ 2 * len Y + exc j (j ≫ (act y).app A) ≤ a.size + 3 * θ + ε

variable [Abelian K'] [SemiLength K']

def Reaches {A Z} (k : Z ⟶ E.obj A) (s δ : ℝ) : Prop :=
  ∃ (B : K') (t : A ⟶ B) (a : _), is B a ∧ isoError t ≤ 0 ∧ len a.U ≤ rank a.u ∧ exc (k ≫ E.map t) a.u ≤ δ ∧ s ≤ a.size + δ

def Saturated : Prop := ∀ {A Z} (k : Z ⟶ E.obj A) {s}, (∀ δ > 0, Reaches is k s δ) → Reaches is k s 0

variable {act y is} [E.Additive]

omit [SemiLength K'] in
theorem Gens.push (h : Gens act y is 0) {A B} (t : A ⟶ B) {a} (m : is A a) (l : len a.U ≤ rank (a.u ≫ E.map t)) :
    ∃ c, is B c ∧ len c.U ≤ rank c.u ∧ a.size ≤ c.size ∧ ∀ {Z} (k : Z ⟶ _), exc k c.u ≤ exc k (a.u ≫ E.map t) := by
  obtain ⟨c, n, mono, ⟨w, v, e, k⟩, -, le⟩ := h.sum t 0 m m
  refine ⟨c, n, by simpa using mono, ?_, fun k => by simpa [exc] using le (cokernel.π k)⟩
  have := h.epi n
  have r := rank_sylvester w c.ρ
  rw [k, rank_of_epi c.ρ] at r
  rw [← e] at l
  unfold Gen.size
  linarith [rank_comp_le_mid a.ρ (J.map v), rank_comp_le_left w c.u, rank_le_tgt w]

variable (E) in
structure Descends (E' : NullSerreQuotient K' ⥤ NullSerreQuotient C) where
  iso (X : K') : (Q C).obj (E.obj X) ≅ E'.obj ((Q K').obj X)
  natural {X Y : K'} (f : X ⟶ Y) : (iso X).hom ≫ E'.map ((Q K').map f) = (Q C).map (E.map f) ≫ (iso Y).hom

variable [Abelian K] [SemiLength K] {E' : NullSerreQuotient K' ⥤ NullSerreQuotient C} {J' : NullSerreQuotient K ⥤ NullSerreQuotient C} (α : Descends E E') (β : Descends J J')

abbrev Gen.down {X A} (a : Gen J (E.obj X)) (e : (Q K').obj X ≅ A) : Gen J' (E'.obj A) :=
  ⟨_, _, (Q C).map a.u ≫ (α.iso X).hom ≫ E'.map e.hom, (Q C).map a.ρ ≫ (β.iso a.A).hom⟩

omit [E.Additive] in
theorem Gen.size_down {X A} (a : Gen J (E.obj X)) (e : _ ≅ A) : (a.down α β e).size = a.size := by simp [size, ← len_congr (β.iso _)]

variable (is) in
def Down (A) (a : Gen J' (E'.obj A)) : Prop := ∃ X b e, is X b ∧ b.down α β e = a

theorem exists_image {Z : NullSerreQuotient C} (k : Z ⟶ (Q C).obj X) : ∃ (Y : C) (j : Y ⟶ X), ∀ {V W} (m : _ ⟶ W) (u : V ⟶ W), exc (k ≫ m) u = exc ((Q C).map j ≫ m) u := by
  obtain ⟨Z, rfl⟩ := NullSerreQuotient.obj_surjective Z
  obtain ⟨Y, j, s, _, e⟩ := NullSerreQuotient.exists_rightFraction k
  exact ⟨Y, j, fun m u => by rw [← e, Category.assoc, exc_epi_comp_left _ ((Q C).map s)]⟩

theorem exc_map_Q_eq {U V : C} (j : U ⟶ X) (h : V ⟶ X) : exc ((Q C).map j) ((Q C).map h) = exc j h := by rw [← rank_map_π, NullSerreQuotient.rank_map, exc]

omit [E.Additive] in
theorem Gens.neglect (h : Gens act y is 0) {act' : S → (E' ⟶ E')} (comm : ∀ f X, (α.iso X).hom ≫ (act' f).app _ = (Q C).map ((act f).app X) ≫ (α.iso X).hom) :
    Gens act' y (Down is α β) 0 where
  epi := by rintro _ _ ⟨X, a, e, m, rfl⟩; have := h.epi m; infer_instance
  desc := by
    rintro _ _ _ g ⟨X, a, e, m, rfl⟩ z
    obtain ⟨φ, k⟩ := h.desc _ m (cokernel.condition a.u)
    refine ⟨(β.iso _).inv ≫ (Q C).map φ ≫ (PreservesCokernel.iso (Q C) a.u).hom ≫ cokernel.desc _ _ ((Category.assoc ..).symm.trans z), ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc, NatTrans.naturality_assoc, reassoc_of% comm]
    rw [← Functor.map_comp_assoc, k, Functor.map_comp_assoc, Functor.map_comp_assoc, PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]
  sum := by
    rintro A B D f f' _ _ ⟨X, a, e, m, rfl⟩ ⟨Y, b, e', n, rfl⟩
    obtain ⟨Z, s, t, d, hs, ht⟩ : ∃ (Z : K') (s : X ⟶ Z) (t : Y ⟶ Z) (d : (Q K').obj Z ≅ D), (Q K').map s ≫ d.hom = e.hom ≫ f ∧ (Q K').map t ≫ d.hom = e'.hom ≫ f' := by
      obtain ⟨D, rfl⟩ := NullSerreQuotient.obj_surjective D
      obtain ⟨_, s, i, _, p⟩ := NullSerreQuotient.exists_leftFraction (e.hom ≫ f)
      obtain ⟨Z, t, j, _, q⟩ := NullSerreQuotient.exists_leftFraction (e'.hom ≫ f' ≫ (Q K').map i)
      exact ⟨Z, s ≫ j, t, (asIso ((Q K').map i) ≪≫ asIso ((Q K').map j)).symm, by simp [← p], by simp [← q]⟩
    obtain ⟨c, k, mono, p, q, le⟩ := h.sum s t m n
    have move {X A} (a : Gen J (E.obj X)) {e : _ ≅ A} {s f} (h : (Q K').map s ≫ d.hom = e.hom ≫ f) :
        (a.down α β e).u ≫ E'.map f = (Q C).map (a.u ≫ E.map s) ≫ (α.iso Z).hom ≫ E'.map d.hom := by
      simp only [Category.assoc]; rw [← E'.map_comp, ← h, E'.map_comp, reassoc_of% α.natural, Functor.map_comp_assoc]
    have maps {X A} {a : Gen J (E.obj X)} {e : _ ≅ A} {s f} (h : (Q K').map s ≫ d.hom = e.hom ≫ f) :
        a.Maps c (E.map s) → (a.down α β e).Maps (c.down α β d) (E'.map f) := fun ⟨w, v, p, q⟩ =>
      ⟨(Q C).map w, (Q K).map v, by rw [move a h, ← p, Functor.map_comp_assoc], by
        dsimp only; rw [Category.assoc, β.natural, ← Functor.map_comp_assoc, q, Functor.map_comp_assoc]⟩
    refine ⟨c.down α β d, ⟨_, _, _, k, rfl⟩, by simpa using mono, maps hs p, maps ht q, @fun V g => ?_⟩
    obtain ⟨V, rfl⟩ := NullSerreQuotient.obj_surjective V
    obtain ⟨_, g', z, _, w⟩ := NullSerreQuotient.exists_leftFraction (((α.iso Z).hom ≫ E'.map d.hom) ≫ g)
    have r {U} (u : U ⟶ _) : rank (((Q C).map u ≫ (α.iso Z).hom ≫ E'.map d.hom) ≫ g) = rank (u ≫ g') := by
      rw [← rank_comp_mono _ ((Q C).map z), Category.assoc _ _ g, Category.assoc, w, ← Functor.map_comp, NullSerreQuotient.rank_map]
    rw [move a hs, move b ht, r, r, r]; exact le g'
  ex {A Y Z θ} j k _ l := by
    obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective A
    obtain ⟨Y', j', mono, e, w⟩ := NullSerreQuotient.exists_subobject (j ≫ (α.iso X).inv)
    obtain rfl := (Iso.eq_comp_inv _).1 w
    obtain ⟨Z', k', same⟩ := exists_image (k ≫ (α.iso X).inv)
    replace same {V} (u : V ⟶ _) : exc k ((Q C).map u ≫ (α.iso X).hom) = exc k' u := by simpa [exc_comp_mono, exc_map_Q_eq] using same (α.iso X).hom ((Q C).map u ≫ (α.iso X).hom)
    have move (f) : ((e.hom ≫ (Q C).map j') ≫ (α.iso X).hom) ≫ (act' f).app _ = e.hom ≫ (Q C).map (j' ≫ (act f).app X) ≫ (α.iso X).hom := by simp [comm]
    simp only [move, exc_epi_comp_right _ e.hom, same] at l ⊢
    obtain ⟨a, m, p, q, r⟩ := h.ex j' k' mono l
    exact ⟨a.down α β (.refl _), ⟨_, _, _, m, rfl⟩, by simpa using p, by simpa [same] using q, by rwa [Gen.size_down, exc_comp_mono, exc_epi_comp_left, exc_map_Q_eq, len_congr e]⟩

theorem Saturated.neglect (sat : Saturated is) (h : Gens act y is 0) : Saturated (Down is α β) := @fun A Z k s l => by
  obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective A
  obtain ⟨Y, j, same⟩ := exists_image (k ≫ (α.iso X).inv)
  replace same {X' B V} (t : X ⟶ X') (d : _ ≅ B) (u : V ⟶ _) :
      exc (k ≫ E'.map ((Q K').map t ≫ d.hom)) ((Q C).map u ≫ (α.iso X').hom ≫ E'.map d.hom) = exc (j ≫ E.map t) u := by
    have := same ((α.iso X).hom ≫ E'.map ((Q K').map t ≫ d.hom)) ((Q C).map u ≫ (α.iso X').hom ≫ E'.map d.hom)
    rw [Category.assoc, Iso.inv_hom_id_assoc] at this
    rw [this, E'.map_comp, reassoc_of% α.natural, ← Functor.map_comp_assoc, exc_comp_mono, exc_map_Q_eq]
  have err {X Y : K'} (t : X ⟶ Y) : isoError ((Q K').map t) = isoError t := by rw [isoError_map, one_mul]
  obtain ⟨B, t, a, m, p, q, r, z⟩ := sat j (s := s) fun δ pos => by
    obtain ⟨B, t, _, ⟨X', a, e, m, rfl⟩, p, q, r, z⟩ := l δ pos
    have := isoError_eq_zero_iff.1 (p.antisymm (isoError_nonneg t))
    obtain ⟨D, t', i, _, w⟩ := NullSerreQuotient.exists_leftFraction (t ≫ e.inv)
    let d := (asIso ((Q K').map i)).symm ≪≫ e
    have u : (a.down α β e).u = (Q C).map (a.u ≫ E.map i) ≫ (α.iso D).hom ≫ E'.map d.hom := by simp [d, ← reassoc_of% α.natural]
    rw [u, rank_comp_mono, NullSerreQuotient.rank_map] at q
    rw [u, show t = (Q K').map t' ≫ d.hom by simp [d, ← w], same] at r
    obtain ⟨c, n, mono, big, le⟩ := h.push i m q
    exact ⟨D, t', c, n, by rw [← err, ← w, isoError_of_isIso], mono, (le _).trans r, by linarith [a.size_down α β e]⟩
  exact ⟨_, (Q K').map t ≫ (Iso.refl _).hom, a.down α β (.refl _), ⟨_, _, _, m, rfl⟩, by simpa [err] using p, by simpa using q, (same ..).trans_le r,
    by rwa [Gen.size_down]⟩

end FormsAsCovers.Sheaf.Fibre
