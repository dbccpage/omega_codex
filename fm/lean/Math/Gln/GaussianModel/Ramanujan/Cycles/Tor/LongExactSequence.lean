import Gln.GaussianModel.Ramanujan.Cycles.Tor.EulerCharacteristic

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Tor

theorem Tor.snake {k : Type} [CommRing k] {X : Variety k} {A₁ A₂ A₃ B₁ B₂ B₃ C : X.Mod} {a : A₁ ⟶ A₂} {a' : A₂ ⟶ A₃} {b : B₁ ⟶ B₂} {b' : B₂ ⟶ B₃}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {π : B₁ ⟶ C} (c : ∀ m, f₂ (a m) = b (f₁ m)) (c' : ∀ m, f₃ (a' m) = b' (f₂ m))
    (ea : Exact a.hom a'.hom) (sa : Surjective a'.hom) (ib : Injective b.hom) (eb : Exact b.hom b'.hom) (eπ : Exact f₁.hom π.hom) :
    ∃ δ : Mod.ker f₃ ⟶ C, (∀ z, δ z = 0 ↔ ∃ x, f₂ x = 0 ∧ a' x = z.1) ∧ ∀ y, (∃ z, δ z = π y) ↔ ∃ x, f₂ x = b y := by
  let p : Mod.ker (a' ≫ f₃) ⟶ Mod.ker f₃ := Mod.subMap a' _ _ fun _ h => h
  have sp : Surjective p.hom := by
    rintro ⟨z, h⟩
    obtain ⟨x, rfl⟩ := sa z
    exact ⟨⟨x, h⟩, rfl⟩
  obtain ⟨r, (hr : ∀ x, b (r x) = f₂ x.1)⟩ := exists_lift (A₂.incl (a' ≫ f₃).hom.ker ≫ f₂) ib fun x => (eb _).1 ((c' _).symm.trans x.2)
  obtain ⟨δ, (hδ : ∀ x, δ (p x) = π (r x))⟩ := exists_desc (r ≫ π) sp fun x h => by
    obtain ⟨m, e⟩ := (ea x.1).1 (congrArg Subtype.val h)
    exact (eπ (r x)).2 ⟨m, ib (by rw [hr, ← c, e])⟩
  refine ⟨δ, fun z => ⟨fun h => ?_, fun ⟨x, h, e⟩ => ?_⟩, fun y => ⟨fun ⟨z, h⟩ => ?_, fun ⟨x, h⟩ => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := sp z
    obtain ⟨m, e⟩ := (eπ _).1 ((hδ x).symm.trans h)
    exact ⟨x.1 - a m, by rw [map_sub, c, e, hr, sub_self], by rw [map_sub, ea.apply_apply_eq_zero, sub_zero]; rfl⟩
  · have m : f₃ (a' x) = 0 := by rw [c', h, map_zero]
    obtain rfl : p ⟨x, m⟩ = z := Subtype.ext e
    rw [hδ, (map_eq_zero_iff _ ib).1 ((hr ⟨x, m⟩).trans h), map_zero]
  · obtain ⟨x, rfl⟩ := sp z
    obtain ⟨m, e⟩ := (eπ (y - r x)).1 (by rw [map_sub, ← hδ, h, sub_self])
    exact ⟨a m + x.1, by rw [map_add, c, e, map_sub, hr, sub_add_cancel]⟩
  · have m : f₃ (a' x) = 0 := by rw [c', h, eb.apply_apply_eq_zero]
    exact ⟨_, (hδ ⟨x, m⟩).trans (congrArg _ (ib ((hr _).trans h)))⟩

namespace RightExact
variable {k k' : Type} [Field k] [CommRing k'] {X : Variety k} {Y : Variety k'} (T : X.RightExact Y) {U V V' W : X.Mod} {u : U ⟶ V} {v : V ⟶ W}

theorem map_map (u : U ⟶ V) (v : V ⟶ W) (m) : T.map v (T.map u m) = T.map (u ≫ v) m := congr($(T.map_comp u v).hom m).symm

theorem map_syzMap (u : V ⟶ W) (m) : T.map (toCover W) (T.map (syzygyMap₂ u) m) = T.map (coverMap u) (T.map (toCover V) m) := by
  rw [map_map, map_map, syzygyMap₂_toCover]

def torMap : ∀ {V W : X.Mod} (_ : V ⟶ W) (i : ℕ), T.tor V i ⟶ T.tor W i
  | _, _, u, 0 => T.map u
  | V, W, u, 1 => Mod.subMap (T.map (syzygyMap₂ u)) (T.map (toCover V)).hom.ker (T.map (toCover W)).hom.ker fun m h => by
    rw [LinearMap.mem_ker] at h ⊢; rw [map_syzMap, h, map_zero]
  | _, _, u, i + 2 => torMap (syzygyMap₂ u) (i + 1)

theorem mem_first (h : Short u v) {m} (z : T.map (toCover V) (T.map (syzygyMap₂ u) m) = 0) : T.map (toCover U) m = 0 :=
  T.inj h.cover inferInstance (by rw [← map_syzMap, z, map_zero])

theorem exact_torMap (h : Short u v) (i : ℕ) : Exact (T.torMap u i).hom (T.torMap v i).hom := by
  obtain _ | i := i
  · exact T.exact h.exact h.surj
  induction i generalizing U V W with
  | succ i ih => exact ih h.syz
  | zero =>
    have e := T.exact h.syz.exact h.syz.surj
    refine fun ⟨x, hx⟩ => ⟨fun z => ?_, fun ⟨m, z⟩ => Subtype.ext ((e x).2 ⟨m.1, congrArg Subtype.val z⟩)⟩
    obtain ⟨m, rfl⟩ := (e x).1 (congrArg Subtype.val z)
    exact ⟨⟨m, T.mem_first h hx⟩, rfl⟩

theorem exists_first (h : Short u v) : ∃ δ : T.tor W 1 ⟶ T.obj U, Exact (T.torMap v 1).hom δ.hom ∧ Exact δ.hom (T.map u).hom := by
  have e (V : X.Mod) := T.exact (short_cover V).exact (short_cover V).surj
  obtain ⟨δ, a, b⟩ := snake (T.map_syzMap u) (T.map_syzMap v) (T.exact h.syz.exact h.syz.surj) (T.surj h.syz.surj) (T.inj h.cover inferInstance)
    (T.exact h.cover.exact h.cover.surj) (e U)
  refine ⟨δ, fun z => (a z).trans ⟨fun ⟨x, m, c⟩ => ⟨⟨x, m⟩, Subtype.ext c⟩, fun ⟨x, c⟩ => ⟨x.1, x.2, congrArg Subtype.val c⟩⟩,
    (T.surj (short_cover U).surj).forall.2 fun y => .trans ?_ (b y).symm⟩
  rw [map_map, ← coverMap_toBase, ← map_map]
  exact e V _

theorem connecting_succ (i : ℕ) (h : ∃ δ : T.tor (syz W) (i + 2) ⟶ T.tor (syz U) (i + 1),
    Exact (T.torMap (syzygyMap₂ v) (i + 2)).hom δ.hom ∧ Exact δ.hom (T.torMap (syzygyMap₂ u) (i + 1)).hom) :
    ∃ δ : T.tor W (i + 3) ⟶ T.tor U (i + 2), Exact (T.torMap v (i + 3)).hom δ.hom ∧ Exact δ.hom (T.torMap u (i + 2)).hom := by
  have e {V W : X.Mod} (u : V ⟶ W) (i : ℕ) : Arrow.mk (T.torMap u (i + 2)) = Arrow.mk (T.torMap (syzygyMap₂ u) (i + 1)) := rfl
  let P (a b : Arrow Y.Mod) := ∃ δ : a.right ⟶ b.left, Exact a.hom.hom δ.hom ∧ Exact δ.hom b.hom.hom
  exact (congrArg₂ P (e v (i + 1)) (e u i)).mpr h

theorem exists_connecting (h : Short u v) (i : ℕ) :
    ∃ δ : T.tor W (i + 1) ⟶ T.tor U i, Exact (T.torMap v (i + 1)).hom δ.hom ∧ Exact δ.hom (T.torMap u i).hom := by
  obtain _ | i := i
  · exact T.exists_first h
  induction i generalizing U V W with
  | succ i ih => exact T.connecting_succ i (ih h.syz)
  | zero =>
    obtain ⟨δ, a, b⟩ := T.exists_first h.syz
    exact ⟨Mod.lift δ (T.map (toCover U)).hom.ker fun m => T.mem_first h (by rw [b.apply_apply_eq_zero, map_zero]),
      fun m => Subtype.ext_iff.trans (a m),
      fun m => Subtype.ext_iff.trans ((b m.1).trans (exists_congr fun _ => ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩))⟩

theorem exists_onto_ker (h : Short u v) (i : ℕ) :
    ∃ δ : T.tor W (i + 1) ⟶ Mod.ker (T.torMap u i), Exact (T.torMap v (i + 1)).hom δ.hom ∧ Surjective δ.hom :=
  let ⟨δ, a, b⟩ := T.exists_connecting h i
  ⟨Mod.lift δ _ b.apply_apply_eq_zero, fun m => Subtype.ext_iff.trans (a m), fun m => ((b m.1).1 m.2).imp fun _ => Subtype.ext⟩

end RightExact

namespace Chain.Split
variable {k k' : Type} [Field k] [CommRing k'] {X : Variety k} {Y : Variety k'} {K : X.Chain} (s : K.Split) (T : X.RightExact Y)

theorem first_map : Nonempty ((K.map T.1).H 0 ≅ T.obj (s.C 0)) :=
  nonempty_H_zero (K := K.map T.1) (T.exact (s.exact 0) (s.short 0).surj) (T.surj (s.short 0).surj)

theorem next_map (n : ℕ) : Mod.IsExt (Mod.ker (T.map (s.q n))) ((K.map T.1).H (n + 1)) (Mod.ker (T.map (s.i n))) := by
  obtain ⟨j, i, e⟩ := exists_H_succ (K := K.map T.1) (n := n) (T.exact (s.exact _) (s.short _).surj) (T.surj (s.short _).surj)
    (T.map (s.q n) ≫ T.map (s.i n)) fun m => by rw [← T.map_comp, T.map_map, s.comp]
  obtain ⟨a, (ha : ∀ m, j (a m) = m.1)⟩ := exists_lift (Mod.incl _ (T.map (s.q n)).hom.ker) i fun m =>
    (e m.1).1 ((congrArg (T.map (s.i n)).hom m.2).trans (map_zero _))
  refine ⟨a, Mod.lift (j ≫ T.map (s.q n)) _ e.apply_apply_eq_zero, fun x y h => Subtype.ext (by rw [← ha, ← ha]; exact congrArg _ h),
    fun m => ⟨fun h => ⟨⟨j m, congrArg Subtype.val h⟩, i (ha _)⟩, ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((congrArg (T.map (s.q n)).hom (ha x)).trans x.2)
  · obtain ⟨x, rfl⟩ := T.surj (s.surj n) z
    obtain ⟨m, rfl⟩ := (e x).1 h
    exact ⟨m, rfl⟩

end Chain.Split
end RamanujanBound.Variety
