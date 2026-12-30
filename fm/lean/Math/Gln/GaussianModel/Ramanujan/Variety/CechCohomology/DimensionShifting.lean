import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DirectSums

noncomputable section
namespace RamanujanBound.Variety.Shift
open Function LocalizedModule

section
variable {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B} {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {a : A} {b : B}

variable (a M) in
abbrev Away := LocalizedModule (.powers a) M

variable (a M) in
def toAway : M →ₗ[A] Away M a := mkLinearMap _ _

instance : IsLocalizedModule (.powers a) (toAway M a) := inferInstanceAs (IsLocalizedModule _ (mkLinearMap _ _))

variable (a M) in
theorem away_bijective (n : ℕ) : Bijective fun m : Away M a => a ^ n • m :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (S := .powers a) (toAway M a) ⟨_, n, rfl⟩)

theorem away_surj (x : Away M a) : ∃ (n : ℕ) (m : M), a ^ n • x = toAway M a m := by
  obtain ⟨⟨m, _, n, rfl⟩, h⟩ := IsLocalizedModule.surj (.powers a) (toAway M a) x
  exact ⟨n, m, h⟩

theorem toAway_eq_zero {m : M} : toAway M a m = 0 ↔ ∃ n : ℕ, a ^ n • m = 0 := by
  rw [IsLocalizedModule.eq_zero_iff (.powers a)]
  exact ⟨fun ⟨⟨_, n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨_, n, rfl⟩, h⟩⟩

theorem away_ext (h : σ a = b) {u v : Away M a →ₛₗ[σ] Away N b} (e : ∀ m, u (toAway M a m) = v (toAway M a m)) : u = v :=
  LinearMap.ext fun x => by
    obtain ⟨n, m, hm⟩ := away_surj x
    exact (away_bijective N b n).1 (by simpa [← hm, h] using e m)

theorem exists_awayMap (h : σ a = b) (u : M →ₛₗ[σ] N) : ∃ v : Away M a →ₛₗ[σ] Away N b, ∀ m, v (toAway M a m) = toAway N b (u m) := by
  subst h
  let := Module.compHom (Away N (σ a)) σ
  let g : M →ₗ[A] Away N (σ a) := ⟨⟨fun m => toAway N _ (u m), by simp⟩, fun c m => by simp; rfl⟩
  have hg (x : Submonoid.powers a) : IsUnit (algebraMap A (Module.End A (Away N (σ a))) x) := by
    obtain ⟨_, n, rfl⟩ := x
    exact (Module.End.isUnit_iff _).2 (show Bijective fun m : Away N (σ a) => σ (a ^ n) • m from map_pow σ a n ▸ away_bijective N (σ a) n)
  let v := IsLocalizedModule.lift (.powers a) (toAway M a) g hg
  exact ⟨⟨v.toAddHom, v.map_smul⟩, IsLocalizedModule.lift_apply _ _ g hg⟩

def awayMap (h : σ a = b) : (M →ₛₗ[σ] N) →ₗ[B] Away M a →ₛₗ[σ] Away N b where
  toFun u := (exists_awayMap h u).choose
  map_add' u v := away_ext h fun m => by
    rw [LinearMap.add_apply, (exists_awayMap h _).choose_spec, (exists_awayMap h _).choose_spec, (exists_awayMap h _).choose_spec]; simp
  map_smul' c u := away_ext h fun m => by
    rw [LinearMap.smul_apply, (exists_awayMap h _).choose_spec, (exists_awayMap h _).choose_spec]; simp

@[simp] theorem awayMap_toAway (h : σ a = b) (u : M →ₛₗ[σ] N) (m : M) : awayMap h u (toAway M a m) = toAway N b (u m) :=
  (exists_awayMap h u).choose_spec m

theorem smul_awayMap (h : σ a = b) (u : M →ₛₗ[σ] N) {x : Away M a} {n : ℕ} {m : M} (e : a ^ n • x = toAway M a m) :
    b ^ n • awayMap h u x = toAway N b (u m) := by
  rw [← awayMap_toAway h, ← e, map_smulₛₗ, map_pow]; simp only [h]

variable {ι : Type} {s : ι → A} {t : ι → B}

variable (s M) in
abbrev Hull := ∀ j, Away M (s j)

variable (s M) in
def toHull : M →ₗ[A] Hull M s := .pi fun j => toAway M (s j)

@[simp] theorem toHull_apply (m : M) (j : ι) : toHull M s m j = toAway M (s j) m := rfl

variable (s M) in
abbrev Next := Hull M s ⧸ (toHull M s).range

variable (s M) in
abbrev toNext : Hull M s →ₗ[A] Next M s := Submodule.mkQ _

variable (h : ∀ j, σ (s j) = t j) (u : M →ₛₗ[σ] N)

def hullMap : (M →ₛₗ[σ] N) →ₗ[B] Hull M s →ₛₗ[σ] Hull N t where
  toFun u := ⟨⟨fun x j => awayMap (h j) u (x j), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  map_add' _ _ := LinearMap.ext fun _ => by ext; simp
  map_smul' _ _ := LinearMap.ext fun _ => by ext; simp

theorem hullMap_apply (x : Hull M s) (j : ι) : hullMap h u x j = awayMap (h j) u (x j) := rfl

@[simp] theorem hullMap_toHull (m : M) : hullMap h u (toHull M s m) = toHull N t (u m) := funext fun _ => awayMap_toAway ..

def nextMap : (M →ₛₗ[σ] N) →ₗ[B] Next M s →ₛₗ[σ] Next N t where
  toFun u := Submodule.mapQ _ _ (hullMap h u) (by rintro _ ⟨m, rfl⟩; simp)
  map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => by simp)
  map_smul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => by simp)

theorem nextMap_toNext (x : Hull M s) : nextMap h u (toNext M s x) = toNext N t (hullMap h u x) := rfl

theorem hullMap_square {C D P Q : Type} [CommRing C] [CommRing D] [AddCommGroup P] [Module C P] [AddCommGroup Q] [Module D Q] {τ : B →+* D}
    {σ' : A →+* C} {τ' : C →+* D} {t' : ι → C} {r : ι → D} (h₁ : ∀ j, τ (t j) = r j) (h' : ∀ j, σ' (s j) = t' j) (h₁' : ∀ j, τ' (t' j) = r j)
    (v : N →ₛₗ[τ] Q) (u' : M →ₛₗ[σ'] P) (v' : P →ₛₗ[τ'] Q) (e : ∀ m, v (u m) = v' (u' m)) (x : Hull M s) :
    hullMap h₁ v (hullMap h u x) = hullMap h₁' v' (hullMap h' u' x) := funext fun j => by
  obtain ⟨n, m, hm⟩ := away_surj (x j)
  exact (away_bijective Q (r j) n).1 <| (smul_awayMap (h₁ j) v (smul_awayMap (h j) u hm)).trans <|
    e m ▸ (smul_awayMap (h₁' j) v' (smul_awayMap (h' j) u' hm)).symm

@[simp] theorem hullMap_id (x : Hull M s) : hullMap (σ := .id A) (t := s) (fun _ => rfl) .id x = x := funext fun j => by
  obtain ⟨n, m, hm⟩ := away_surj (x j)
  exact (away_bijective M (s j) n).1 ((smul_awayMap (σ := .id A) rfl .id hm).trans hm.symm)

end

variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {M : Type} [AddCommGroup M] [Module X.A M] {ι : Type}
  {s : ι → X.A} {i : ℕ}

variable (s) in
def Covers : Prop := X.irr ≤ (Ideal.span (.range s)).radical

theorem Covers.map (h : Covers s) (f : Map Y X) : Covers fun j => f.ring (s j) :=
  f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono h).trans <| (Ideal.map_radical_le _).trans <| by
    rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem Covers.pow (h : Covers s) (n : ι → ℕ) : Covers fun j => s j ^ n j :=
  h.trans <| Ideal.radical_le_radical_iff.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => ⟨n j, Ideal.subset_span ⟨j, rfl⟩⟩

theorem Covers.mem_torsion (h : Covers s) {m : M} (z : ∀ j, ∃ n : ℕ, s j ^ n • m = 0) : m ∈ X.torsion M :=
  mem_torsion_iff_radical.2 <| h.trans <| Ideal.radical_le_radical_iff.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 z

variable (M) in
theorem Covers.null (h : Covers s) : X.Null (toHull M s).ker :=
  null_submodule.2 fun _ z => h.mem_torsion fun j => toAway_eq_zero.1 (congrFun z j)

variable (M) in
theorem Covers.exact (h : Covers s) : X.ShortExact (toHull M s) (toNext M s) := .coker (h.null M)

variable (X) in
def size : ℕ := (exists_forms X.irr_fg).choose

variable (X) in
def genForm : Fin (size X) → X.Form := (exists_forms X.irr_fg).choose_spec.choose

variable (X) in
abbrev gen (j : Fin (size X)) : X.A := (genForm X j).val

theorem span_gen : Ideal.span (.range (gen X)) = X.irr := (exists_forms X.irr_fg).choose_spec.choose_spec
theorem gen_mem (j : Fin (size X)) : gen X j ∈ X.irr := span_gen.le (Ideal.subset_span ⟨j, rfl⟩)

variable (X) in
theorem covers : Covers (gen X) := span_gen.ge.trans Ideal.le_radical

theorem H_hull (c : X.H (i + 1) (Hull M (gen X))) : c = 0 :=
  (X.piH _ _).map_eq_zero_iff.1 <| funext fun j => H_eq_zero_of_chart (Ideal.le_radical (gen_mem j)) (smul_bijective_away M _) _

variable (X M i) in
theorem δ_surjective : Surjective (((covers X).exact M).δ i) := fun c => (((covers X).exact M).exact₁ i c).1 (H_hull _)

end RamanujanBound.Variety.Shift
