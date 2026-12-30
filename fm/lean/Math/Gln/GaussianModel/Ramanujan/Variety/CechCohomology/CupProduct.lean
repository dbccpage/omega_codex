import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback

noncomputable section
namespace RamanujanBound.Variety.Map
open Function Shift
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {Z : Variety k''} {f : Map Z X} {g : Map Z Y}
  {M M' N N' N'' P P' P'' : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup M'] [Module X.A M']
  [AddCommGroup N] [Module Y.A N] [AddCommGroup N'] [Module Y.A N'] [AddCommGroup N''] [Module Y.A N'']
  [AddCommGroup P] [Module Z.A P] [AddCommGroup P'] [Module Z.A P'] [AddCommGroup P''] [Module Z.A P''] {i j n : ℕ}

variable (f g M N P) in
abbrev Bil := M →ₛₗ[f.ring] N →ₛₗ[g.ring] P

variable (μ : Bil f g M N P) (c : X.H i M)

def cupZero : Y.H 0 N →ₛₗ[g.ring] Z.H i P :=
  (LinearEquiv.ofBijective _ (Z.mapH_toH_bijective P i)).symm.toLinearMap.comp
    (((f.mapHₗ i M (Z.H 0 P)).flip c).comp ((g.mapHₗ 0 N P).comp μ).flip)

theorem mapH_cupZero (d : Y.H 0 N) : Z.mapH i (Z.toH P) (cupZero μ c d) = f.mapH i (((g.mapHₗ 0 N P).comp μ).flip d) c :=
  (LinearEquiv.ofBijective _ (Z.mapH_toH_bijective P i)).apply_symm_apply _

variable (f g) in
def cupTrans : ∀ j, Trans g f.ring M j (i + j)
  | 0 => ⟨fun A => cupZero A.u c, fun {A B} p d => (Z.mapH_toH_bijective B.N i).1 <| by
      change _ = Z.mapH i _ (Z.mapH i _ _)
      rw [mapH_cupZero, Variety.mapH_mapH (i := i), show Z.toH B.N ∘ₗ p.r = Z.mapH 0 p.r ∘ₗ Z.toH A.N by ext; simp, ← Variety.mapH_mapH,
        mapH_cupZero, ← f.mapH_natural (((g.mapHₗ 0 A.M A.N).comp A.u).flip d) (((g.mapHₗ 0 B.M B.N).comp B.u).flip (Y.mapH 0 p.l d))
          LinearMap.id (Z.mapH 0 p.r) fun m => g.mapH_natural (A.u m) (B.u m) p.l p.r (p.comm m) d, mapH_id, LinearMap.id_apply]⟩
  | j + 1 => (cupTrans j).succ

def cupWith (j : ℕ) : Y.H j N →ₛₗ[g.ring] Z.H (i + j) P := (cupTrans f g c j).app ⟨N, P, μ⟩

theorem cupWith_zero (d : Y.H 0 N) : Z.mapH i (Z.toH P) (cupWith μ c 0 d) = f.mapH i (((g.mapHₗ 0 N P).comp μ).flip d) c := mapH_cupZero μ c d

def Bil.hull : Bil f g M (Hull N (gen Y)) (Hull P fun j => g.ring (gen Y j)) := (hullMap fun _ => rfl).comp μ
def Bil.next : Bil f g M (Next N (gen Y)) (Next P fun j => g.ring (gen Y j)) := (nextMap fun _ => rfl).comp μ

theorem Bil.hull_toHull (m : M) (n : N) : μ.hull m (toHull _ _ n) = toHull _ _ (μ m n) := hullMap_toHull ..
theorem Bil.next_toNext (m : M) (x) : μ.next m (toNext _ _ x) = toNext _ _ (μ.hull m x) := rfl

theorem cupWith_hull (d : Y.H j (Next N (gen Y))) :
    cupWith μ c (j + 1) (((covers Y).exact N).δ j d) = (((covers Y).map g).exact P).δ (i + j) (cupWith μ.next c j d) :=
  (cupTrans f g c j).succ_δ (A := ⟨N, P, μ⟩)
    { B := ⟨_, _, μ.hull⟩, C := ⟨_, _, μ.next⟩, p := ⟨_, _, μ.hull_toHull⟩, q := ⟨_, _, μ.next_toNext⟩, E := (covers Y).exact N,
      F := ((covers Y).map g).exact P } d

theorem cupWith_add (c' : X.H i M) (d : Y.H j N) : cupWith μ (c + c') j d = cupWith μ c j d + cupWith μ c' j d := by
  induction j generalizing N P with
  | zero => exact (Z.mapH_toH_bijective P i).1 (by rw [map_add (Z.mapH i _), cupWith_zero, cupWith_zero, cupWith_zero, map_add])
  | succ j ih =>
    obtain ⟨d, rfl⟩ := δ_surjective Y N j d
    rw [cupWith_hull, cupWith_hull, cupWith_hull, ih, map_add]

theorem cupWith_smul (a : X.A) (d : Y.H j N) : cupWith μ (a • c) j d = f.ring a • cupWith μ c j d := by
  induction j generalizing N P with
  | zero => exact (Z.mapH_toH_bijective P i).1 (by rw [map_smul (Z.mapH i _), cupWith_zero, cupWith_zero, map_smulₛₗ])
  | succ j ih =>
    obtain ⟨d, rfl⟩ := δ_surjective Y N j d
    rw [cupWith_hull, cupWith_hull, ih, map_smul]

theorem cupWith_mapH (u : M' →ₗ[X.A] M) (c : X.H i M') (d : Y.H j N) : cupWith μ (X.mapH i u c) j d = cupWith (μ.comp u) c j d := by
  induction j generalizing N P with
  | zero =>
    refine (Z.mapH_toH_bijective P i).1 ?_
    rw [cupWith_zero, cupWith_zero, f.mapH_natural (((g.mapHₗ 0 N P).comp (μ.comp u)).flip d) _ u .id fun _ => rfl, mapH_id, LinearMap.id_apply]
  | succ j ih =>
    obtain ⟨d, rfl⟩ := δ_surjective Y N j d
    rw [cupWith_hull, cupWith_hull, ih]; rfl

def cup (e : i + j = n) : Bil f g (X.H i M) (Y.H j N) (Z.H n P) :=
  e ▸ ⟨⟨(cupWith μ · j), fun c c' => LinearMap.ext (cupWith_add μ c c')⟩, fun a c => LinearMap.ext (cupWith_smul μ c a)⟩

theorem cup_toH (x : N) : cup μ (add_zero i) c (Y.toH N x) = f.mapH i (μ.flip x) c := (Z.mapH_toH_bijective P i).1 <|
  (mapH_cupZero μ c _).trans <| by
    rw [← f.mapH_natural (μ.flip x) (((g.mapHₗ 0 N P).comp μ).flip (Y.toH N x)) .id _ fun m => g.mapH_toH (μ m) x, mapH_id, LinearMap.id_apply]

theorem cup_natural (μ' : Bil f g M' N' P') (u : M →ₗ[X.A] M') (v : N →ₗ[Y.A] N') (w : P →ₗ[Z.A] P') (h : ∀ m x, μ' (u m) (v x) = w (μ m x))
    (e : i + j = n) (c : X.H i M) (d : Y.H j N) : cup μ' e (X.mapH i u c) (Y.mapH j v d) = Z.mapH n w (cup μ e c d) := by
  subst e
  exact (cupWith_mapH μ' u c _).trans ((cupTrans f g c j).natural (A := ⟨N, P, μ⟩) (B := ⟨N', P', μ'.comp u⟩) ⟨v, w, h⟩ d)

theorem cup_δ {p : N →ₗ[Y.A] N'} {p' : N' →ₗ[Y.A] N''} {q : P →ₗ[Z.A] P'} {q' : P' →ₗ[Z.A] P''} (E : Y.ShortExact p p') (F : Z.ShortExact q q')
    (μ' : Bil f g M N' P') (μ'' : Bil f g M N'' P'') (h : ∀ m x, μ' m (p x) = q (μ m x)) (h' : ∀ m x, μ'' m (p' x) = q' (μ' m x))
    (e : i + j = n) (c : X.H i M) (d : Y.H j N'') : cup μ (n := n + 1) (by omega) c (E.δ j d) = F.δ n (cup μ'' e c d) := by
  subst e
  exact (cupTrans f g c j).succ_δ (A := ⟨N, P, μ⟩) { B := ⟨_, _, μ'⟩, C := ⟨_, _, μ''⟩, p := ⟨p, q, h⟩, q := ⟨p', q', h'⟩, E, F } d

theorem cup_mem {M : X.Mod} {N : Y.Mod} {P : Z.Mod} (μ : Bil f g M N P)
    (h : ∀ a, ∀ m ∈ M.deg a, ∀ b, ∀ x ∈ N.deg b, μ m x ∈ P.deg (f.deg a + g.deg b)) (e : i + j = n) {a : X.G} {b : Y.G} {c : X.H i M}
    {d : Y.H j N} (hc : c ∈ (M.H i).deg a) (hd : d ∈ (N.H j).deg b) : cup μ e c d ∈ (P.H n).deg (f.deg a + g.deg b) := by
  subst e
  have add (a : X.G) (b b' : Y.G) : f.deg a + g.deg (b + b') = f.deg a + g.deg b + g.deg b' := by rw [map_add, add_assoc]
  change cupWith μ c j d ∈ _
  induction j generalizing N P with
  | zero =>
    refine Mod.mem_of_injective (u := Mod.mapH P.toH i) (Z.mapH_toH_bijective P i).1 ?_
    change Z.mapH i (Z.toH P) _ ∈ _
    rw [cupWith_zero]
    exact f.mapH_mem_of_degree_shift (N := P.H 0) (d := (f.deg · + g.deg b)) (by simp [add_right_comm]) _
      (fun a m hm => g.mapH_mem_of_degree_shift (d := (f.deg a + g.deg ·)) (add a) (μ m) (h a m hm) hd) hc
  | succ j ih =>
    obtain ⟨d, mem, rfl⟩ := ShortExact.exists₁ (f := η N (genForm Y)) (g := π N _) ((covers Y).exact N) hd (H_hull _)
    have := ShortExact.δ_mem (f := η P (forms g)) (g := π P _) (((covers Y).map g).exact P)
      (ih (N := next N (genForm Y)) (P := next P (forms g)) μ.next (fun a m hm => nextMap_mem (d := (f.deg a + g.deg ·)) (add a) (h a m hm)) mem)
    exact (cupWith_hull μ c d).symm.subst (motive := (· ∈ (P.H _).deg _)) this

attribute [irreducible] cup

end RamanujanBound.Variety.Map
