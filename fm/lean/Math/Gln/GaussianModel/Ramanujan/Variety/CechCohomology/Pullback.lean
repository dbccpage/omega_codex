import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.UniversalDeltaFunctor
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HullSupports

noncomputable section
namespace RamanujanBound.Variety.Map
open CategoryTheory Function Shift
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} (f : Map Y X) {i : ℕ}
  {M M' M'' N N' N'' P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup M'] [Module X.A M'] [AddCommGroup M''] [Module X.A M'']
  [AddCommGroup N] [Module Y.A N] [AddCommGroup N'] [Module Y.A N'] [AddCommGroup N''] [Module Y.A N''] [AddCommGroup P] [Module W.A P]

def mapH (f : Map Y X) (i : ℕ) (u : M →ₛₗ[f.ring] N) : X.H i M →ₛₗ[f.ring] Y.H i N := (Shift.pull f i).app (arr u)

@[simp] theorem mapH_toH (u : M →ₛₗ[f.ring] N) (m : M) : f.mapH 0 u (X.toH M m) = Y.toH N (u m) :=
  (sec_toH ((1 : Y.A) • u) m).trans (by rw [one_smul])

theorem mapH_natural (u : M →ₛₗ[f.ring] N) (u' : M' →ₛₗ[f.ring] N') (p : M →ₗ[X.A] M') (q : N →ₗ[Y.A] N') (h : ∀ m, u' (p m) = q (u m))
    (c : X.H i M) : f.mapH i u' (X.mapH i p c) = Y.mapH i q (f.mapH i u c) :=
  (Shift.pull f i).natural (A := arr u) (B := arr u') ⟨p, q, by simp [h]⟩ c

theorem mapH_δ {p : M →ₗ[X.A] M'} {p' : M' →ₗ[X.A] M''} {q : N →ₗ[Y.A] N'} {q' : N' →ₗ[Y.A] N''} (E : X.ShortExact p p') (F : Y.ShortExact q q')
    (u : M →ₛₗ[f.ring] N) (u' : M' →ₛₗ[f.ring] N') (u'' : M'' →ₛₗ[f.ring] N'') (h : ∀ m, u' (p m) = q (u m)) (h' : ∀ m, u'' (p' m) = q' (u' m))
    (c : X.H i M'') : f.mapH (i + 1) u (E.δ i c) = F.δ i (f.mapH i u'' c) :=
  (Shift.pull f i).succ_δ (A := arr u) { B := arr u', C := arr u'', p := ⟨p, q, by simp [h]⟩, q := ⟨p', q', by simp [h']⟩, E, F } c

attribute [irreducible] mapH

theorem mapH_connecting_nextMap {ι : Type} {s : ι → X.A} {t : ι → Y.A} (hs : Covers s) (ht : Covers t) (h : ∀ j, f.ring (s j) = t j) (u : M →ₛₗ[f.ring] N)
    (c : X.H i (Next M s)) : f.mapH (i + 1) u ((hs.exact M).δ i c) = (ht.exact N).δ i (f.mapH i (nextMap h u) c) :=
  f.mapH_δ _ _ u (hullMap h u) _ (hullMap_toHull h u) (nextMap_toNext h u) c

theorem mapH_add (u v : M →ₛₗ[f.ring] N) : f.mapH i (u + v) = f.mapH i u + f.mapH i v := LinearMap.ext fun c => by
  let w : M →ₛₗ[f.ring] N × N := (LinearMap.inl Y.A N N).comp u + (LinearMap.inr Y.A N N).comp v
  have (u' : M →ₛₗ[f.ring] N) q h := f.mapH_natural w u' .id q h c
  simp only [mapH_id, LinearMap.id_apply] at this
  rw [LinearMap.add_apply, this u (.fst ..) (by simp [w]), this v (.snd ..) (by simp [w]), this (u + v) (.fst .. + .snd ..) (by simp [w]),
    Variety.mapH_add, LinearMap.add_apply]

theorem mapH_smul (b : Y.A) (u : M →ₛₗ[f.ring] N) : f.mapH i (b • u) = b • f.mapH i u :=
  LinearMap.ext fun c => by simpa using f.mapH_natural u (b • u) .id (b • .id) (fun _ => rfl) c

variable (i M N) in
def mapHₗ : (M →ₛₗ[f.ring] N) →ₗ[Y.A] X.H i M →ₛₗ[f.ring] Y.H i N := ⟨⟨f.mapH i, f.mapH_add⟩, f.mapH_smul⟩

@[simp] theorem mapHₗ_apply (u : M →ₛₗ[f.ring] N) : f.mapHₗ i M N u = f.mapH i u := rfl

theorem mapH_mapH (g : Map W Y) (l : Map W X) (hl : ∀ a, g.ring (f.ring a) = l.ring a) (u : M →ₛₗ[f.ring] N) (v : N →ₛₗ[g.ring] P)
    (w : M →ₛₗ[l.ring] P) (h : ∀ m, v (u m) = w m) (c : X.H i M) : g.mapH i v (f.mapH i u c) = l.mapH i w c := by
  induction i generalizing M N P with
  | zero =>
    have : RingHomCompTriple f.ring g.ring l.ring := ⟨RingHom.ext hl⟩
    exact LinearMap.congr_fun (sec_ext (f := l) (u := (g.mapH 0 v).comp (f.mapH 0 u)) fun m => by simp [h]) c
  | succ i ih =>
    obtain ⟨c, rfl⟩ := δ_surjective X M i c
    have s := covers X
    rw [f.mapH_connecting_nextMap s (s.map f) fun _ => rfl, g.mapH_connecting_nextMap (s.map f) (s.map l) fun _ => hl _, l.mapH_connecting_nextMap s (s.map l) fun _ => rfl, ih]
    rintro ⟨x⟩
    exact congrArg (toNext _ _) ((hullMap_square (τ' := .id _) _ u _ (fun _ => rfl) (fun _ => rfl) v w .id h x).trans (hullMap_id _))

theorem mapH_of_id (f : Map X X) (hf : ∀ a, f.ring a = a) (u : M →ₛₗ[f.ring] M') (p : M →ₗ[X.A] M') (h : ∀ m, u m = p m) (c : X.H i M) :
    f.mapH i u c = X.mapH i p c := by
  induction i generalizing M M' with
  | zero => exact LinearMap.congr_fun (sec_ext (u := f.mapH 0 u) (v := ⟨(X.mapH 0 p).toAddHom, by simp [hf]⟩) fun m => by simp [h]) c
  | succ i ih =>
    obtain ⟨c, rfl⟩ := δ_surjective X M i c
    have s := covers X
    have e (j) : RingHom.id X.A (gen X j) = gen X j := rfl
    rw [f.mapH_connecting_nextMap s s fun _ => hf _, (s.exact M).mapH_δ (s.exact M') p _ _ (hullMap_toHull e p) (nextMap_toNext e p), ih]
    rintro ⟨x⟩
    have := hullMap_square (fun j => hf (gen X j)) u e e e .id p .id h x
    rw [hullMap_id, hullMap_id] at this
    exact congrArg (toNext _ _) this

theorem mapH_mem_of_degree_shift {M : X.Mod} {N : Y.Mod} {d : X.G → Y.G} (hd : ∀ g h, d (g + h) = d g + f.deg h) (u : M →ₛₗ[f.ring] N)
    (hu : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (d g)) {g : X.G} {c : X.H i M} (hc : c ∈ (M.H i).deg g) : f.mapH i u c ∈ (N.H i).deg (d g) := by
  induction i generalizing M N with
  | zero =>
    refine (N.H 0).mem_iff_proj.2 (((covers X).map f).eq fun j => ?_)
    obtain ⟨n, m, hm, e⟩ := Mod.exists_mem_deg_toH_eq_pow_smul (Ideal.le_radical (gen_mem j)) hc
    refine ⟨n, ((N.H 0).proj_add_smul (Y.pow_mem (forms f j).mem n) _ _).symm.trans ((N.H 0).proj_of_mem ?_)⟩
    have : Y.toH N (u m) ∈ (N.H 0).deg _ := N.toH.map_mem (hu _ m hm)
    rwa [← f.mapH_toH, e, map_smulₛₗ, map_pow, hd, map_nsmul, add_comm] at this
  | succ i ih =>
    obtain ⟨b, hb, rfl⟩ := ShortExact.exists₁ (f := η M (genForm X)) (g := π M _) ((covers X).exact M) hc (H_hull _)
    have := ShortExact.δ_mem (f := η N (forms f)) (g := π N _) (((covers X).map f).exact N)
      (ih (M := next M (genForm X)) (N := next N (forms f)) _ (nextMap_mem hd hu) hb)
    exact (f.mapH_connecting_nextMap (covers X) ((covers X).map f) (fun _ => rfl) u b).symm.subst (motive := (· ∈ (N.H _).deg _)) this

theorem mapH_mem {M : X.Mod} {N : Y.Mod} (u : M →ₛₗ[f.ring] N) (hu : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) {g : X.G} {c : X.H i M}
    (hc : c ∈ (M.H i).deg g) : f.mapH i u c ∈ (N.H i).deg (f.deg g) := f.mapH_mem_of_degree_shift f.deg.map_add u hu hc

variable (N) in
def Tight : Prop := ∃ C : ∀ (L : Type) [AddCommGroup L] [Module Y.A L], Prop, C N ∧
  ∀ (L : Type) [AddCommGroup L] [Module Y.A L], C L → Acyclic Y (Hull L fun j => f.ring (gen X j)) ∧ C (Next L fun j => f.ring (gen X j))

theorem tight_of_unit {t : Y.A} (b : Bijective fun n : N => t • n)
    (h : ∀ P ∈ Module.support Y.A N, t ∉ P.asIdeal → Y.irr ≤ P.asIdeal → X.irr.map f.ring ≤ P.asIdeal) : f.Tight N := by
  refine ⟨fun L _ _ => (Bijective fun n : L => t • n) ∧ Module.support Y.A L ⊆ Module.support Y.A N, ⟨b, le_rfl⟩,
    fun L _ _ ⟨b, s⟩ => ⟨?_, next_unit b _, support_next.trans s⟩⟩
  refine .pi fun j => .of_support (a := t * f.ring (gen X j)) ?_ fun P m le =>
    P.2.mul_mem_iff_mem_or_mem.2 (or_iff_not_imp_left.2 fun n => h P (s (support_away m)) n le (Ideal.mem_map_of_mem _ (gen_mem j)))
  simp only [mul_smul]
  exact (away_unit b _).comp (smul_bijective_away L _)

theorem tight_of_support (h : ∀ P ∈ Module.support Y.A N, Y.irr ≤ P.asIdeal → X.irr.map f.ring ≤ P.asIdeal) : f.Tight N :=
  f.tight_of_unit (t := 1) (by simp only [one_smul]; exact bijective_id) fun P m _ => h P m

theorem tight_of_le (hf : X.irr.map f.ring ≤ Y.irr.radical) : f.Tight N := f.tight_of_support fun P _ h => hf.trans (P.2.radical_le_iff.2 h)

namespace Tight
variable {f}

protected theorem next (h : f.Tight N) : f.Tight (Next N fun j => f.ring (gen X j)) := h.imp fun _ h => ⟨(h.2 N h.1).2, h.2⟩

protected theorem acyclic (h : f.Tight N) : Acyclic Y (Hull N fun j => f.ring (gen X j)) := h.elim fun _ h => (h.2 N h.1).1

theorem bijective (h : f.Tight N) (u : M →ₛₗ[f.ring] N) (hu : Bijective u) (i : ℕ) : Bijective (f.mapH i u) := by
  have s := covers X
  have hull {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module Y.A N] (h : f.Tight N) {u : M →ₛₗ[f.ring] N}
      (hu : Bijective u) : ∀ i, Bijective (f.mapH i (hullMap (s := gen X) (fun _ => rfl) u))
    | 0 => by
      rw [← Bijective.of_comp_iff _ (acyclic X M).zero]
      simpa only [comp_def, mapH_toH] using h.acyclic.zero.comp (hullMap_bijective (s := gen X) (fun _ => rfl) hu)
    | i + 1 => ⟨(injective_iff_map_eq_zero _).2 fun c _ => H_hull c, fun d => ⟨0, by rw [map_zero, h.acyclic.succ d]⟩⟩
  have inj {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module Y.A N] (h : f.Tight N) {u : M →ₛₗ[f.ring] N}
      (hu : Bijective u) : Injective (f.mapH 0 u) := fun c d e => (s.exact M).injective <| (hull h hu 0).1 <| by
    simp only [f.mapH_natural u _ _ _ (hullMap_toHull (s := gen X) (fun _ => rfl) u), e]
  induction i generalizing M N with
  | zero =>
    have F := (s.map f).exact N
    refine ⟨inj h hu, fun d => ?_⟩
    obtain ⟨b, e⟩ := (hull h hu 0).2 (Y.mapH 0 (toHull N _) d)
    obtain ⟨c, rfl⟩ := ((s.exact M).exact₂ 0 b).1 <| inj h.next (nextMap_bijective (fun _ => rfl) hu) <| by
      rw [f.mapH_natural _ _ _ _ (nextMap_toNext _ u), e, (F.exact₂ 0).apply_apply_eq_zero, map_zero]
    exact ⟨c, F.injective (by rw [← e, f.mapH_natural u _ _ _ (hullMap_toHull _ u)])⟩
  | succ i ih =>
    have F := (s.map f).exact N
    have ih := ih h.next _ (nextMap_bijective (s := gen X) (fun _ => rfl) hu)
    refine ⟨(injective_iff_map_eq_zero _).2 fun c z => ?_, fun d => ?_⟩
    · obtain ⟨c, rfl⟩ := δ_surjective X M i c
      rw [f.mapH_connecting_nextMap s (s.map f) fun _ => rfl] at z
      obtain ⟨b, e⟩ := (F.exact₃ i _).1 z
      obtain ⟨b, rfl⟩ := (hull h hu i).2 b
      exact ((s.exact M).exact₃ i _).2 ⟨b, ih.1 (by rw [f.mapH_natural _ _ _ _ (nextMap_toNext _ u), e])⟩
    · obtain ⟨b, rfl⟩ := (F.exact₁ i d).1 (h.acyclic.succ _)
      obtain ⟨b, rfl⟩ := ih.2 b
      exact ⟨_, f.mapH_connecting_nextMap s (s.map f) _ u b⟩

theorem bijOn {M : X.Mod} {N : Y.Mod} (h : f.Tight N) (u : M →ₛₗ[f.ring] N) (hu : ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g))) (i : ℕ)
    (g : X.G) : Set.BijOn (f.mapH i u) ((M.H i).deg g) ((N.H i).deg (f.deg g)) := by
  have s := covers X
  have surj {M : X.Mod} {N : Y.Mod} (h : f.Tight N) {u : M →ₛₗ[f.ring] N} (hu : ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g))) :
      ∀ i, ∀ d ∈ ((hull N (forms f)).H i).deg (f.deg g), ∃ c ∈ ((hull M (genForm X)).H i).deg g,
        f.mapH i (hullMap (s := gen X) (fun _ => rfl) u) c = d
    | 0, d, hd => by
      obtain ⟨y, hy, rfl⟩ := Mod.exists_preimage (Mod.toH _) hd (h.acyclic.zero.2 d)
      obtain ⟨x, hx, rfl⟩ := (hullMap_bijOn hu g).surjOn hy
      exact ⟨_, (Mod.toH _).map_mem hx, f.mapH_toH _ x⟩
    | i + 1, d, _ => ⟨0, zero_mem _, (map_zero _).trans (h.acyclic.succ d).symm⟩
  have inj {M : X.Mod} {N : Y.Mod} (h : f.Tight N) {u : M →ₛₗ[f.ring] N} (hu : ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g)))
      (c) (hc : c ∈ (M.H 0).deg g) (z : f.mapH 0 u c = 0) : c = 0 := (s.exact M).injective <| by
    obtain ⟨x, hx, (e : X.toH _ x = X.mapH 0 (toHull M (gen X)) c)⟩ :=
      Mod.exists_preimage (Mod.toH _) ((Mod.mapH (η M (genForm X)) 0).map_mem hc) ((acyclic X M).zero.2 _)
    have := f.mapH_natural u _ _ _ (hullMap_toHull (s := gen X) (fun _ => rfl) u) c
    rw [z, ← e, mapH_toH] at this
    rw [← e, (hullMap_bijOn hu g).injOn hx (Submodule.zero_mem _) (h.acyclic.zero.1 (this.trans (by simp))), map_zero, map_zero]
  induction i generalizing M N with
  | zero =>
    have F := (s.map f).exact N
    refine ⟨fun _ => f.mapH_mem u fun g => (hu g).1, (Set.injOn_iff_map_eq_zero _ _).2 (inj h hu), fun d hd => ?_⟩
    obtain ⟨b, hb, e⟩ := surj h hu 0 (Y.mapH 0 (toHull N _) d) ((Mod.mapH (η N (forms f)) 0).map_mem hd)
    obtain ⟨c, hc, rfl⟩ := ShortExact.exists₂ (f := η M (genForm X)) (g := π M _) (s.exact M) hb <|
      inj (N := next N (forms f)) h.next (nextMap_bijOn hu) _ ((Mod.mapH (π M (genForm X)) 0).map_mem hb) <|
        (f.mapH_natural _ _ _ _ (nextMap_toNext _ u) b).trans (by rw [e, (F.exact₂ 0).apply_apply_eq_zero])
    exact ⟨c, hc, F.injective ((f.mapH_natural u _ _ _ (hullMap_toHull _ u) c).symm.trans e)⟩
  | succ i ih =>
    have F : Y.ShortExact (η N (forms f)).hom (π N _).hom := (s.map f).exact N
    have E : X.ShortExact (η M (genForm X)).hom (π M _).hom := s.exact M
    have ih := ih (M := next M (genForm X)) (N := next N (forms f)) h.next _ (nextMap_bijOn hu)
    refine ⟨fun _ => f.mapH_mem u fun g => (hu g).1, (Set.injOn_iff_map_eq_zero _ _).2 fun c hc z => ?_, fun d hd => ?_⟩
    · obtain ⟨c, mem, rfl⟩ := E.exists₁ hc (H_hull _)
      obtain ⟨b, hb', e⟩ := F.exists₃ (ih.1 mem) ((f.mapH_connecting_nextMap s (s.map f) (fun _ => rfl) u c).symm.trans z)
      obtain ⟨b, hb, rfl⟩ := surj h hu i b hb'
      exact (E.exact₃ i _).2 ⟨b, ih.injOn ((Mod.mapH (π M _) i).map_mem hb) mem ((f.mapH_natural _ _ _ _ (nextMap_toNext _ u) b).trans e)⟩
    · obtain ⟨b, hb', rfl⟩ := F.exists₁ hd (h.acyclic.succ _)
      obtain ⟨b, hb, rfl⟩ := ih.surjOn hb'
      exact ⟨_, E.δ_mem hb, f.mapH_connecting_nextMap s (s.map f) _ u b⟩

end Tight

theorem mapH_bijective (hf : X.irr.map f.ring ≤ Y.irr.radical) (u : M →ₛₗ[f.ring] N) (hu : Bijective u) (i : ℕ) : Bijective (f.mapH i u) :=
  (f.tight_of_le hf).bijective u hu i

theorem mapH_bijOn (hf : X.irr.map f.ring ≤ Y.irr.radical) {M : X.Mod} {N : Y.Mod} (u : M →ₛₗ[f.ring] N)
    (hu : ∀ g, Set.BijOn u (M.deg g) (N.deg (f.deg g))) (i : ℕ) (g : X.G) :
    Set.BijOn (f.mapH i u) ((M.H i).deg g) ((N.H i).deg (f.deg g)) := (f.tight_of_le hf).bijOn u hu i g

end Map

open Function in
theorem Mod.good_iff_part {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {g : X.G} :
    M.Good g ↔ Bijective (M.toH.part g) ∧ ∀ i, (M.H (i + 1)).deg g = ⊥ :=
  ⟨fun h => ⟨h.bijOn.bijective, h.higher⟩, fun ⟨b, h⟩ =>
    have m : Set.MapsTo (X.toH M) (M.deg g) ((M.H 0).deg g) := fun _ => M.toH.map_mem
    ⟨⟨m, m.restrict_inj.1 b.1, m.restrict_surjective_iff.1 b.2⟩, h⟩⟩

end RamanujanBound.Variety
