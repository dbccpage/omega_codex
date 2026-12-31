import Gln.GaussianModel.Ramanujan.Sheaf.Regular
import Gln.GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound
open CategoryTheory Limits Function Variety Filter

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {g h : X.G} {M N : X.Mod} {Z : Set X.Point}

namespace Variety

theorem Polarises.large_H_eq_bot (hh : X.Polarises h) (g : X.G) :
    ∀ᶠ a in X.large, ∀ M : X.Mod, M.Regular h g → ∀ i, (M.H (i + 1)).deg a = ⊥ := by
  obtain ⟨n, top⟩ := X.exists_H_eq_zero
  obtain ⟨l, e, res⟩ := Mod.exists_resolved hh g n
  replace e : (l.map fun j => g + j • h).length = n := by simpa
  generalize (l.map fun j => g + j • h) = l at e res
  have O : X.O.IsRegular := eventually_large.2 fun _ hh => hh.eventually_good _
  filter_upwards [l.finite_toSet.eventually_all.2 fun b _ => (tendsto_add_large (-b)).eventually O] with a good M r i
  replace r := res M r
  replace e : n ≤ i + 1 + l.length := by omega
  clear res
  induction l generalizing M i with
  | nil => exact (Submodule.eq_bot_iff _).2 fun c _ => top M _ e c
  | cons b l ih =>
    obtain ⟨ι, f, null, r⟩ := r
    refine ShortExact.bot₃ (f := Mod.incl _ f.hom.ker) (g := f) (.ker null) (Mod.H_free_eq_bot.2 fun _ => (good b (by simp)).higher i) ?_
    exact ih (fun b m => good b (.tail _ m)) _ _ r (by simp at e; omega)

theorem SaturatedOn.exists_hom_of_ray (s : X.SaturatedOn .univ N) (hh : X.Ample h) (φ : ℕ → M →+ N)
    (mem : ∀ n, ∀ m ∈ M.deg (g + n • h), φ n m ∈ N.deg (g + n • h))
    (mul : ∀ n j, ∀ x ∈ X.deg (j • h), ∀ m ∈ M.deg (g + n • h), φ (n + j) (x • m) = x • φ n m) :
    ∃ u : M ⟶ N, ∀ n, ∀ m ∈ M.deg (g + n • h), u m = φ n m := by
  let v (i : Σ n : ℕ, M.deg (g + n • h)) : M.prod N := (i.2, φ i.1 i.2)
  have d i : v i ∈ (M.prod N).deg (g + i.1 • h) := ⟨i.2.2, mem _ _ i.2.2⟩
  have : (M.prod N).Homog (.span X.A (.range v)) := Mod.homog_span _ (Set.forall_mem_range.2 fun i => ⟨_, d i⟩)
  let j := (M.prod N).incl (.span X.A (.range v))
  refine (s.exists_hom (f := j ≫ Mod.fst M N) (.mk (Mod.injOn_of_deg _ fun x _ a w hw z => ?_) (Mod.surjOn_of_deg _ fun x _ a m hm => ?_))
    (j ≫ Mod.snd M N)).imp fun u e n m hm => e ⟨_, Submodule.subset_span ⟨⟨n, m, hm⟩, rfl⟩⟩
  · let V : Submodule k (M.prod N) :=
      { carrier := {w | ∀ᶠ n : ℕ in atTop, ∀ y ∈ X.deg (g - a + n • h), φ n (y • w.1) = y • w.2}
        zero_mem' := .of_forall (by simp)
        add_mem' p q := (p.and q).mono fun n e y m => by simp [e.1 y m, e.2 y m]
        smul_mem' c w p := p.mono fun n e y m => by simpa [smul_comm y c] using e _ (Submodule.smul_mem _ c m) }
    have m : w.1 ∈ V := Mod.mem_span_deg _ d hw w.2 fun i y hy => (eventually_ge_atTop i.1).mono fun n l z hz => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
      simpa [mul_smul, v] using mul i.1 n (z * y) (X.mul_mem hz hy (by module)) _ i.2.2
    obtain ⟨n, e, gen⟩ := (Eventually.and m (hh.eventually_generated (g - a))).exists
    obtain ⟨y, hy, o⟩ := gen x
    replace z : w.1.1 = 0 := z
    exact ⟨y, o, Subtype.ext (Prod.ext (by simp [z]) (by simpa [z] using (e y hy).symm))⟩
  · obtain ⟨n, y, hy, o⟩ := (hh x (g - a)).exists
    exact ⟨y, o, ⟨_, Submodule.subset_span ⟨⟨n, y • m, M.smul_mem' hy hm⟩, rfl⟩⟩, rfl⟩

end Variety

namespace GrMod
variable {C : Type} [SmallCategory C] [Abelian C] {E F : X.Sheaf C}

theorem good_of_saturated (s : X.SaturatedOn .univ M) (z : ∀ i, (M.H (i + 1)).deg g = ⊥) : M.Good g :=
  have b := Mod.saturated_iff.1 s
  .of (fun _ _ t => (map_eq_zero_iff _ b.1).1 (toH_eq_zero.2 t)) (fun c _ => b.2 c) z

theorem isRegular_of_ray (s : X.SaturatedOn .univ E.el) (hh : X.Polarises h) (r : E.el.Regular h g) : E.IsRegular :=
  ⟨(hh.large_H_eq_bot g).mono fun _ z => good_of_saturated s (z _ r)⟩

omit [X.Projective] in
theorem H_eq_bot_iff_of_isoOn {u : M ⟶ N} (i : X.IsoOn .univ u.hom) (n : ℕ) : (M.H n).deg g = ⊥ ↔ (N.H n).deg g = ⊥ := by
  simp only [← Submodule.subsingleton_iff_eq_bot]
  exact (Mod.partEquiv (Mod.isoOfBijective (Mod.mapH u n) (Mod.mapH_bijective i n)) g).subsingleton_congr

theorem isRegular_sat_of_ray [HasSat .univ E] (hh : X.Polarises h) (r : E.el.Regular h g) : E.sat.IsRegular :=
  isRegular_of_ray (E.saturated _) hh fun n => good_sat.2 (r n).higher

theorem exists_of_ray (ρ : FreydMitchellRing C → (M ⟶ M)) (hh : X.Polarises h) (r : M.Regular h g)
    (d : ∀ᶠ n : ℕ in atTop, Definable (fun r => ρ r) (M.deg (g + n • h) : Set M)) :
    ∃ (E : X.Sheaf C) (u : M ⟶ E.el), E.IsRegular ∧ X.SaturatedOn .univ E.el ∧ E.el.Regular h g ∧ X.IsoOn .univ u.hom ∧
      ∀ r m, u (ρ r m) = E.op (FreydMitchellEmbedding C) r (u m) := by
  have sat : X.SaturatedOn .univ (M.H 0) := saturated_H _
  have c r m : M.toH (ρ r m) = Mod.mapH (ρ r) 0 (M.toH m) := (mapH_toH ..).symm
  obtain ⟨E, e, b, eq⟩ := exists_sheaf (M.H 0) (fun r => (Mod.mapH (ρ r) 0).hom) <| definable_of_ray sat _ hh.ample <|
    d.mono fun n d => (r n).bijOn.image_eq ▸ d.image M.toH.hom.toAddMonoidHom (r n).bijOn.injOn c
  obtain ⟨u, hu⟩ := Mod.exists_lift M.toH b.1 fun _ => b.2 _
  have i : X.IsoOn .univ u.hom := .of_comp_left (g := e.hom) (by rw [← Mod.hom_comp, hu]; exact M.isoOn_univ_toH_hom) (.of_injective b.1)
  replace hu m : e (u m) = M.toH m := congr($hu m)
  have s := sat.of_equiv (.ofBijective e.hom b)
  have r' : E.el.Regular h g := fun n => good_of_saturated s fun j => (H_eq_bot_iff_of_isoOn i _).1 ((r n).higher j)
  exact ⟨E, u, isRegular_of_ray s hh r', s, r', i, fun r m => b.1 (by rw [hu, eq, hu, c])⟩

theorem exists_hom_of_isoOn {q : M ⟶ E.el} (i : X.IsoOn Z q.hom) (s : X.SaturatedOn Z F.el) (u : M ⟶ F.el)
    (c : ∀ r m, ∃ n, q n = E.op (FreydMitchellEmbedding C) r (q m) ∧ u n = F.op (FreydMitchellEmbedding C) r (u m)) : ∃ f : E ⟶ F, ∀ m, f.el (q m) = u m := by
  obtain ⟨v, e⟩ := s.exists_hom i u
  refine ⟨ofElementMap v fun r => LinearMap.congr_fun (s.hom_ext (u := v.hom ∘ₗ (E.op _ r).hom) (v := (F.op _ r).hom ∘ₗ v.hom) i.surj fun m => ?_), by simpa⟩
  obtain ⟨n, a, b⟩ := c r m
  simp [← a, e, b]

theorem exists_hom_of_ray (s : X.SaturatedOn .univ F.el) (hh : X.Ample h) (φ : ∀ n : ℕ, E.obj (g + n • h) ⟶ F.obj (g + n • h))
    (mul : ∀ n j, ∀ x ∈ X.deg (j • h), E.act _ _ x ≫ φ (n + j) = φ n ≫ F.act _ _ x) : ∃ f : E ⟶ F, ∀ n, f.app _ = φ n := by
  obtain ⟨u, e⟩ := s.exists_hom_of_ray (M := E.el) (g := g) hh (fun n => (F.of _ _).comp (((FreydMitchellEmbedding C).map (φ n)).hom.toAddMonoidHom.comp (E.part _ _)))
    (by simp) fun n j x hx m hm => by
      obtain ⟨m, rfl⟩ := (E.mem_deg _).1 hm
      simpa [smul_of _ _ hx (by module : j • h + (g + n • h) = g + (n + j) • h)] using congr((FreydMitchellEmbedding C).map $(mul n j x hx) m)
  refine ⟨ofElementMap u fun r m => ?_, fun n => hom_ext_elements (FreydMitchellEmbedding C) fun m => F.of_injective _ _ (by rw [← modMap_of, modMap_ofEl, e n] <;> simp)⟩
  induction m using E.el.induction with
  | add m n a b => simp [a, b]
  | mem a m hm =>
    refine s.eq fun x _ => ?_
    obtain ⟨n, y, hy, o⟩ := (hh x (g - a)).exists
    obtain ⟨w, c⟩ := (E.mem_deg _).1 (E.el.smul_mem' (l := g + n • h) hy hm)
    refine ⟨⟨_, y, hy⟩, o, ?_⟩
    simp only [← map_smul, ← c]; simp [e n _ (E.of_mem _ _)]

theorem ext_of_ray (s : X.SaturatedOn Z F.el) (hh : X.Ample h) {f f' : E ⟶ F} (e : ∃ᶠ n : ℕ in atTop, f.app (g + n • h) = f'.app _) : f = f' :=
  modMap_injective (FreydMitchellEmbedding C) <| mod_ext fun a m => s.eq fun x _ => by
    obtain ⟨n, e, gen⟩ := (e.and_eventually (hh.eventually_generated (g - a))).exists
    obtain ⟨y, hy, o⟩ := gen x
    exact ⟨⟨_, y, hy⟩, o, by simp only [← map_smul, E.smul_of _ hy (by abel : _ + a = g + n • h)]; simp [e]⟩

end GrMod
end RamanujanBound
