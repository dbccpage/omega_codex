import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubspaceTransfer

namespace FormsAsCovers.Summit.Products.Lat
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Stage

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {e e' t : Point} {c : Copy W W'}
  {u : W.Endo e} {u' : W'.Endo e}

structure Copy.Bears (c : Copy W W') (u : W.Endo e) (u' : W'.Endo e) : Prop where
  map ⦃g : Point⦄ ⦃I : W.Part⦄ ⦃I' : W'.Part⦄ : c.Tracks g I I' → c.Tracks (g + e) (u.map I) (u'.map I')
  comap ⦃g : Point⦄ ⦃I : W.Part⦄ ⦃I' : W'.Part⦄ : c.Tracks (g + e) I I' → g.Pos → c.Tracks g (u.comap I) (u'.comap I')

theorem Copy.Takes.bears (t : c.Takes u u') : c.Bears u u' := ⟨fun _ _ _ h => h.map t, fun _ _ _ h => h.comap t⟩

theorem Copy.Bears.comp {v : W.Endo e'} {v'} {w : W.Endo t} {w'} (h : c.Bears u u') (k : c.Bears v v') (eq : e + e' = t) (a : ∀ I, w.map I = v.map (u.map I))
    (b : ∀ I, Endo.map w' I = v'.map (u'.map I)) : c.Bears w w' := by
  subst eq
  have key {W : Stage F} {u : W.Endo e} {v : W.Endo e'} {w : W.Endo (e + e')} (a : ∀ I, w.map I = v.map (u.map I)) I : w.comap I = u.comap (v.comap I) :=
    w.gc.u_unique (u.gc.compose v.gc) a
  exact ⟨fun g I I' t => by rw [a, b, ← add_assoc]; exact k.map (h.map t), fun g I I' t p => by rw [key a, key b]; exact h.comap (k.comap (by rwa [add_assoc]) (p.add e)) p⟩

namespace Stage.Scalar

def IsFixed (z : W.Scalar e) : Prop :=
  ∃ y : ∀ V : Stage F, V.Scalar e, y W = z ∧ (∀ V n, IsUnit ((y V).1 n).1) ∧ ∀ ⦃V V'⦄ (c : Copy V V'), c.Bears (y V).endo (y V').endo

theorem IsFixed.isUnit {z : W.Scalar e} : z.IsFixed → ∀ n, IsUnit (z.1 n).1 | ⟨_, e, h, _⟩ => e ▸ h W

theorem IsFixed.mul {z : W.Scalar e} {x : W.Scalar e'} : z.IsFixed → x.IsFixed → (z.mul x).IsFixed := by
  rintro ⟨z, rfl, a, h⟩ ⟨x, rfl, b, k⟩
  exact ⟨fun V => (z V).mul (x V), rfl, fun V n => (b V n).mul (a V n), fun _ _ c => (h c).comp (k c) rfl (Scalar.map_mul _ _) (Scalar.map_mul _ _)⟩

theorem isFixed_monomial (W : Stage F) (φ : F.Monomial e) : (W.monomial (some φ)).IsFixed := ⟨(·.monomial (some φ)), rfl, fun V n =>
  (IsUnit.of_mul_eq_one (a := Lat.unit (V.Y n) (φ.1 n)) (Lat.unit _ (-φ.1 n)) (by rw [← unit_add]; simp)).map (Subring.center _).subtype, fun _ _ c => (c.takes_monomial _).bears⟩

theorem isFixed_point {x : F.Axis} {f i j} {k : ι → ℕ} (y : ∀ V : Stage F, V.Scalar (x.i.by f)) (eq : ∀ V n, (y V).1 n = (V.vertex x f i).1 n - k n • (V.vertex x f j).1 n)
    (unit : ∀ V n, IsUnit ((y V).1 n).1) (W) : (y W).IsFixed := by
  have mem n := sub_mem (x.Q.power_mem f n i) (nsmul_mem (x.Q.power_mem f n j) (k n))
  have form V : y V = V.form x _ mem := Subtype.ext <| funext fun n => (eq V n).trans <| Subtype.ext <| funext fun _ => by
    change UltraPower.diag late ((V.Y n).change.hom _) - k n • UltraPower.diag late ((V.Y n).change.hom _) = UltraPower.diag late ((V.Y n).change.hom (_ - _))
    rw [map_sub, map_sub, map_nsmul, map_nsmul]
  refine ⟨y, rfl, unit, fun V V' c => Copy.Takes.bears ⟨rfl, fun {n a b} p q e => ?_⟩⟩
  replace e : b - a = F.deg (x.i.by f) n := sub_eq_of_eq_add' e.symm
  rw [form, form]
  simpa only [Model.Over.mul, e] using! c.takes_form (mem n) p q e

end Stage.Scalar
end FormsAsCovers.Summit.Products.Lat
