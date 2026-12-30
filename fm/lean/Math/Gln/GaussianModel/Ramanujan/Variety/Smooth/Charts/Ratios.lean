import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs

noncomputable section
namespace RamanujanBound.Variety
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {a a' : X.A} {m n : ℕ}

theorem exists_cofactor {g h : X.G} (ha : a ∈ X.deg g) (ha' : a' ∈ X.deg h) (d : a ∣ a') : ∃ c ∈ X.deg (h - g), a * c = a' := by
  obtain ⟨c, rfl⟩ := d
  exact ⟨_, X.O.proj_mem _ c, (X.O.proj_smul ha h c).symm.trans (X.O.proj_of_mem ha')⟩

section
variable (B : Type) {C : Type} [CommRing B] [Algebra X.A B] [Algebra k B] [IsScalarTower k X.A B]
  [CommRing C] [Algebra Y.A C] [Algebra k' C] [IsScalarTower k' Y.A C] {b b' : X.Form}

def Form.ratioIn (b : X.Form) : X.A →ₗ[k] X.ratios B :=
  (LinearMap.mulRight k (Ring.inverse (algebraMap X.A B b.val)) ∘ₗ (IsScalarTower.toAlgHom k X.A B).toLinearMap ∘ₗ X.O.proj b.deg).codRestrict
    (X.ratios B).toSubmodule fun a => by
      by_cases u : IsUnit (algebraMap X.A B b.val)
      · exact ⟨b.deg, _, X.O.proj_mem _ a, _, b.mem, u, Ring.inverse_mul_cancel_right _ _ u⟩
      · simp [Ring.inverse_non_unit _ u]

variable {B}

theorem Form.eq_ratioIn_iff' (u : IsUnit (algebraMap X.A B b.val)) {z : X.ratios B} :
    z = b.ratioIn B a ↔ z.1 * algebraMap X.A B b.val = algebraMap X.A B (X.O.proj b.deg a) :=
  Subtype.ext_iff.trans (Ring.eq_mul_inverse_iff_mul_eq _ _ _ u)

theorem Form.eq_ratioIn_iff (u : IsUnit (algebraMap X.A B b.val)) (ha : a ∈ X.deg b.deg) {z : X.ratios B} :
    z = b.ratioIn B a ↔ z.1 * algebraMap X.A B b.val = algebraMap X.A B a := by rw [eq_ratioIn_iff' u, X.O.proj_of_mem ha]

theorem Form.ratioIn_spec (u : IsUnit (algebraMap X.A B b.val)) (ha : a ∈ X.deg b.deg) :
    (b.ratioIn B a).1 * algebraMap X.A B b.val = algebraMap X.A B a := (eq_ratioIn_iff u ha).1 rfl

theorem exists_ratioIn (z : X.ratios B) : ∃ b : X.Form, IsUnit (algebraMap X.A B b.val) ∧ ∃ a ∈ X.deg b.deg, z = b.ratioIn B a := by
  obtain ⟨g, a, ha, b, hb, u, e⟩ := z.2
  exact ⟨⟨g, b, hb⟩, u, a, ha, (Form.eq_ratioIn_iff (b := ⟨g, b, hb⟩) u ha).2 e⟩

theorem Form.ratioIn_self (u : IsUnit (algebraMap X.A B b.val)) : b.ratioIn B b.val = 1 := ((eq_ratioIn_iff u b.mem).2 (one_mul _)).symm

theorem Form.ratioIn_mul (u : IsUnit (algebraMap X.A B b.val)) (u' : IsUnit (algebraMap X.A B b'.val)) (ha : a ∈ X.deg b.deg) (a' : X.A) :
    b.ratioIn B a * b'.ratioIn B a' = (b * b').ratioIn B (a * a') := by
  rw [eq_ratioIn_iff' (by rw [val_mul, map_mul]; exact u.mul u'), val_mul, map_mul, Subalgebra.coe_mul, mul_mul_mul_comm, ratioIn_spec u ha,
    (eq_ratioIn_iff' u').1 rfl, ← map_mul]
  exact congrArg _ (X.O.proj_add_smul ha b'.deg a').symm

theorem isUnit_ratios {z : X.ratios B} : IsUnit z ↔ IsUnit z.1 := by
  refine ⟨.map (X.ratios B).val, fun h => ?_⟩
  obtain ⟨g, a, ha, b, hb, u, e⟩ := z.2
  obtain ⟨w, hw⟩ := h.exists_left_inv
  exact .of_mul_eq_one_right ⟨w, g, b, hb, a, ha, e ▸ h.mul u, by rw [← e, ← mul_assoc, hw, one_mul]⟩ (Subtype.ext hw)

instance : IsLocalHom (algebraMap (X.ratios B) B) := ⟨fun _ => isUnit_ratios.2⟩

theorem Form.isUnit_ratioIn (u : IsUnit (algebraMap X.A B b.val)) (ha : a ∈ X.deg b.deg) : IsUnit (b.ratioIn B a) ↔ IsUnit (algebraMap X.A B a) := by
  rw [isUnit_ratios, ← ratioIn_spec u ha, IsUnit.mul_iff, and_iff_left u]

def Map.onRatios (f : Map Y X) (φ : B →+* C) (h : ∀ a, φ (algebraMap X.A B a) = algebraMap Y.A C (f.ring a)) : X.ratios B →+* Y.ratios C :=
  φ.restrict _ _ fun _ ⟨_, a, ha, b, hb, u, e⟩ => ⟨_, _, f.map_mem ha, _, f.map_mem hb, h b ▸ u.map φ, by rw [← h, ← h, ← map_mul, e]⟩

theorem Map.onRatios_ratioIn (f : Map Y X) (φ : B →+* C) (h : ∀ a, φ (algebraMap X.A B a) = algebraMap Y.A C (f.ring a))
    (u : IsUnit (algebraMap X.A B b.val)) (ha : a ∈ X.deg b.deg) : f.onRatios φ h (b.ratioIn B a) = (f.form b).ratioIn C (f.ring a) :=
  (Form.eq_ratioIn_iff (b := f.form b) (h b.val ▸ u.map φ) (f.map_mem ha)).2 <| by
    rw [form_val, ← h, ← h, ← Form.ratioIn_spec u ha, map_mul]; rfl

end

namespace Form
variable (s : X.Form) {t : X.Form}

theorem isUnit_away : IsUnit (algebraMap X.A s.Away s.val) := IsLocalization.Away.algebraMap_isUnit _
theorem isUnit_away_pow (n : ℕ) : IsUnit (algebraMap X.A s.Away (s ^ n).val) := by rw [val_pow, map_pow]; exact s.isUnit_away.pow n
theorem isUnit_away_iff : IsUnit (algebraMap X.A s.Away a) ↔ ∃ m, a ∣ s.val ^ m := IsLocalization.Away.algebraMap_isUnit_iff _

def frac (n : ℕ) : X.A →ₗ[k] s.Chart := (s ^ n).ratioIn s.Away

theorem eq_frac_iff (ha : a ∈ X.deg (n • s.deg)) {z : s.Chart} : z = s.frac n a ↔ z.1 * algebraMap X.A _ s.val ^ n = algebraMap X.A _ a := by
  rw [← map_pow]; exact eq_ratioIn_iff (s.isUnit_away_pow n) ha

theorem frac_spec (ha : a ∈ X.deg (n • s.deg)) : (s.frac n a).1 * algebraMap X.A _ s.val ^ n = algebraMap X.A _ a := (s.eq_frac_iff ha).1 rfl

theorem coe_frac (ha : a ∈ X.deg (n • s.deg)) : (s.frac n a).1 = IsLocalization.mk' (M := .powers s.val) s.Away a ⟨s.val ^ n, n, rfl⟩ :=
  IsLocalization.eq_mk'_iff_mul_eq.2 (ratioIn_spec (s.isUnit_away_pow n) ha)

theorem frac_mul (ha : a ∈ X.deg (m • s.deg)) (n : ℕ) (a' : X.A) : s.frac m a * s.frac n a' = s.frac (m + n) (a * a') := by
  rw [frac, frac, frac, ratioIn_mul (s.isUnit_away_pow m) (s.isUnit_away_pow n) ha, pow_add]

@[simp] theorem frac_self (n : ℕ) : s.frac n (s.val ^ n) = 1 := ratioIn_self (s.isUnit_away_pow n)

theorem frac_cancel (m n : ℕ) (a : X.A) : s.frac (m + n) (s.val ^ m * a) = s.frac n a := by rw [← s.frac_mul (X.pow_mem s.mem m), frac_self, one_mul]

theorem frac_pow (ha : a ∈ X.deg (m • s.deg)) (n : ℕ) : s.frac m a ^ n = s.frac (m * n) (a ^ n) := by
  induction n with
  | zero => simpa using (s.frac_self 0).symm
  | succ n ih => rw [pow_succ', ih, s.frac_mul ha, pow_succ', Nat.mul_succ, add_comm]

theorem exists_frac (z : s.Chart) : ∃ n : ℕ, ∃ a ∈ X.deg (n • s.deg), z = s.frac n a := by
  obtain ⟨g, a, ha, b, hb, u, e⟩ := z.2
  obtain ⟨n, d⟩ := s.isUnit_away_iff.1 u
  obtain ⟨c, hc, e'⟩ := exists_cofactor hb (X.pow_mem s.mem n) d
  have : a * c ∈ X.deg (n • s.deg) := X.mul_mem ha hc
  exact ⟨n, _, this, (s.eq_frac_iff this).2 (by rw [← map_pow, ← e', map_mul, map_mul, ← mul_assoc, e])⟩

theorem eventually_frac (z : s.Chart) : ∀ᶠ n : ℕ in Filter.atTop, ∃ a ∈ X.deg (n • s.deg), z = s.frac n a := by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  refine Filter.eventually_atTop.2 ⟨n, fun l h => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨_, X.mul_mem (X.pow_mem s.mem m) ha (add_smul ..).symm, (s.frac_cancel m n a).symm⟩

theorem frac_eq_zero (ha : a ∈ X.deg (n • s.deg)) : s.frac n a = 0 ↔ ∃ m, s.val ^ m * a = 0 := by
  rw [eq_comm, s.eq_frac_iff ha, ZeroMemClass.coe_zero, zero_mul, eq_comm, IsLocalization.map_eq_zero_iff (.powers s.val)]
  simp [Submonoid.mem_powers_iff]

theorem frac_eq_frac (ha : a ∈ X.deg (m • s.deg)) (ha' : a' ∈ X.deg (n • s.deg)) :
    s.frac m a = s.frac n a' ↔ ∃ l, s.val ^ l * (s.val ^ n * a - s.val ^ m * a') = 0 := by
  rw [← s.frac_eq_zero (n := m + n) (sub_mem (X.mul_mem (X.pow_mem s.mem n) ha (by module)) (X.mul_mem (X.pow_mem s.mem m) ha' (by module))),
    map_sub, frac_cancel, add_comm, frac_cancel, sub_eq_zero]

theorem isUnit_frac (ha : a ∈ X.deg (n • s.deg)) : IsUnit (s.frac n a) ↔ ∃ m, a ∣ s.val ^ m :=
  (isUnit_ratioIn (s.isUnit_away_pow n) ha).trans s.isUnit_away_iff

theorem exists_retraction : ∃ r : s.Away →ₗ[k] s.Chart, ∀ z : s.Chart, r z = z := by
  choose n a e using IsLocalization.Away.surj (S := s.Away) s.val
  have key {z : s.Away} {m : ℕ} {b : X.A} (h : z * algebraMap X.A _ s.val ^ m = algebraMap X.A _ b) : s.frac (n z) (a z) = s.frac m b := by
    obtain ⟨l, hl⟩ := IsLocalization.Away.exists_of_eq (S := s.Away) s.val (a := s.val ^ m * a z) (b := s.val ^ n z * b)
      (by simp only [map_mul, map_pow, ← e, ← h]; ring)
    rw [← s.frac_cancel m, ← s.frac_cancel l, hl, frac_cancel, add_comm, frac_cancel]
  refine ⟨⟨⟨fun z => s.frac (n z) (a z), fun z w => ?_⟩, fun c z => ?_⟩, fun z => ?_⟩
  · rw [key (m := n w + n z) (b := s.val ^ n w * a z + s.val ^ n z * a w) (by simp only [map_add, map_mul, map_pow, ← e]; ring),
      map_add, frac_cancel, add_comm (n w), frac_cancel]
  · refine (key (m := n z) (b := c • a z) ?_).trans (map_smul ..)
    rw [smul_mul_assoc, e]; exact (map_smul (IsScalarTower.toAlgHom k X.A s.Away) ..).symm
  · obtain ⟨m, b, hb, rfl⟩ := s.exists_frac z
    exact key (s.frac_spec hb)

def chartIdeal (I : Ideal X.A) : Ideal s.Chart := (I.map (algebraMap X.A s.Away)).comap (algebraMap s.Chart s.Away)

theorem frac_mem_chartIdeal {I : Ideal X.A} (ha : a ∈ X.deg (n • s.deg)) : s.frac n a ∈ s.chartIdeal I ↔ ∃ m, s.val ^ m * a ∈ I := by
  change (s.frac n a).1 ∈ I.map _ ↔ _
  rw [s.coe_frac ha, IsLocalization.mk'_mem_map_algebraMap_iff]
  simp [Submonoid.mem_powers_iff]

@[gcongr] theorem chartIdeal_mono {I J : Ideal X.A} (h : I ≤ J) : s.chartIdeal I ≤ s.chartIdeal J := Ideal.comap_mono (Ideal.map_mono h)

section
variable {B : Type} [CommRing B] [Algebra X.A B] [Algebra k B] [IsScalarTower k X.A B] (u : IsUnit (algebraMap X.A B s.val))

def chartTo : s.Chart →ₐ[k] X.ratios B :=
  ⟨(Map.id X).onRatios (IsLocalization.Away.lift s.val u) (IsLocalization.Away.lift_eq s.val u), fun c => Subtype.ext <| by
    change IsLocalization.Away.lift s.val u (algebraMap k s.Away c) = algebraMap k B c
    rw [IsScalarTower.algebraMap_apply k X.A, IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply]⟩

theorem coe_chartTo (z : s.Chart) : (s.chartTo u z).1 = IsLocalization.Away.lift s.val u z.1 := rfl

theorem chartTo_frac (ha : a ∈ X.deg (n • s.deg)) : s.chartTo u (s.frac n a) = (s ^ n).ratioIn B a :=
  (Map.id X).onRatios_ratioIn _ (IsLocalization.Away.lift_eq s.val u) (s.isUnit_away_pow n) ha

theorem chartTo_spec (ha : a ∈ X.deg (n • s.deg)) : (s.chartTo u (s.frac n a)).1 * algebraMap X.A B s.val ^ n = algebraMap X.A B a := by
  simpa [coe_chartTo] using congrArg (IsLocalization.Away.lift s.val u) (s.frac_spec ha)

theorem isUnit_chartTo (ha : a ∈ X.deg (n • s.deg)) : IsUnit (s.chartTo u (s.frac n a)) ↔ IsUnit (algebraMap X.A B a) := by
  rw [isUnit_ratios, ← s.chartTo_spec u ha, IsUnit.mul_iff, and_iff_left (u.pow n)]

theorem chartTo_eq_zero (ha : a ∈ X.deg (n • s.deg)) : s.chartTo u (s.frac n a) = 0 ↔ algebraMap X.A B a = 0 := by
  rw [← s.chartTo_spec u ha, (u.pow n).mul_left_eq_zero, ZeroMemClass.coe_eq_zero]

end

abbrev chartRes (h : ∃ m, s.val ∣ t.val ^ m) : s.Chart →ₐ[k] t.Chart := s.chartTo (t.isUnit_away_iff.2 h)

instance (t : X.Form) : Algebra s.Chart (s * t).Chart := (s.chartRes (t := s * t) ⟨1, by simp⟩).toAlgebra
instance (t : X.Form) : IsScalarTower k s.Chart (s * t).Chart := .of_algHom _

end Form

namespace Point
variable (x : X.Point) {b s : X.Form}

theorem isUnit_ring_iff : IsUnit (algebraMap X.A x.Ring a) ↔ a ∉ x.ideal := IsLocalization.AtPrime.isUnit_to_map_iff _ x.ideal a

abbrev frac (b : X.Form) : X.A →ₗ[k] x.Local := b.ratioIn x.Ring

theorem frac_spec (hb : b.val ∉ x.ideal) (ha : a ∈ X.deg b.deg) : (x.frac b a).1 * algebraMap X.A _ b.val = algebraMap X.A _ a :=
  Form.ratioIn_spec (x.isUnit_ring_iff.2 hb) ha

theorem exists_frac (z : x.Local) : ∃ b : X.Form, b.val ∉ x.ideal ∧ ∃ a ∈ X.deg b.deg, z = x.frac b a := by
  simpa only [isUnit_ring_iff] using exists_ratioIn z

theorem isUnit_frac (hb : b.val ∉ x.ideal) (ha : a ∈ X.deg b.deg) : IsUnit (x.frac b a) ↔ a ∉ x.ideal :=
  (Form.isUnit_ratioIn (x.isUnit_ring_iff.2 hb) ha).trans x.isUnit_ring_iff

theorem algebraMap_ring_eq_zero {g : X.G} (ha : a ∈ X.deg g) : algebraMap X.A x.Ring a = 0 ↔ ∃ c : X.Form, c.val ∉ x.ideal ∧ c.val * a = 0 := by
  rw [IsLocalization.map_eq_zero_iff x.ideal.primeCompl]
  refine ⟨fun ⟨c, e⟩ => ?_, fun ⟨c, h, e⟩ => ⟨⟨_, h⟩, e⟩⟩
  obtain ⟨l, h⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := x.ideal)) c.2)
  exact ⟨⟨l, _, X.O.proj_mem l c.1⟩, h, by simpa [e] using (X.O.proj_smul_right ha (l + g) c.1).symm⟩

theorem frac_eq_zero (hb : b.val ∉ x.ideal) (ha : a ∈ X.deg b.deg) : x.frac b a = 0 ↔ ∃ c : X.Form, c.val ∉ x.ideal ∧ c.val * a = 0 := by
  rw [← x.algebraMap_ring_eq_zero ha, ← x.frac_spec hb ha, (x.isUnit_ring_iff.2 hb).mul_left_eq_zero, ZeroMemClass.coe_eq_zero]

instance : IsLocalRing x.Local := (algebraMap x.Local x.Ring).domain_isLocalRing

abbrev germ (h : s.val ∉ x.ideal) : s.Chart →ₐ[k] x.Local := s.chartTo (x.isUnit_ring_iff.2 h)

theorem germ_frac (h : s.val ∉ x.ideal) (ha : a ∈ X.deg (n • s.deg)) : x.germ h (s.frac n a) = x.frac (s ^ n) a := s.chartTo_frac _ ha

end Point

namespace Map
variable (f : Map Y X) (s : X.Form) {t : Y.Form}

def chartTo (h : ∃ m, f.ring s.val ∣ t.val ^ m) : s.Chart →+* t.Chart :=
  f.onRatios (IsLocalization.Away.lift (g := (algebraMap Y.A t.Away).comp f.ring) s.val (t.isUnit_away_iff.2 h)) (IsLocalization.Away.lift_eq _ _)

theorem chartTo_spec (h : ∃ m, f.ring s.val ∣ t.val ^ m) (ha : a ∈ X.deg (n • s.deg)) :
    (f.chartTo s h (s.frac n a)).1 * algebraMap Y.A _ (f.ring s.val) ^ n = algebraMap Y.A _ (f.ring a) := by
  have := congrArg (IsLocalization.Away.lift (g := (algebraMap Y.A t.Away).comp f.ring) s.val (t.isUnit_away_iff.2 h)) (s.frac_spec ha)
  rwa [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this

theorem chartTo_algebraMap [Algebra k k'] [f.Linear] (h : ∃ m, f.ring s.val ∣ t.val ^ m) (c : k) :
    f.chartTo s h (algebraMap k _ c) = algebraMap k' _ (algebraMap k k' c) := Subtype.ext <| by
  change IsLocalization.Away.lift (g := (algebraMap Y.A t.Away).comp f.ring) s.val (t.isUnit_away_iff.2 h) (algebraMap k s.Away c) = algebraMap k' t.Away _
  rw [IsScalarTower.algebraMap_apply k X.A, IsLocalization.Away.lift_eq, RingHom.comp_apply, Linear.commutes, ← IsScalarTower.algebraMap_apply]

abbrev onChart : s.Chart →+* (f.form s).Chart := f.chartTo s ⟨1, by simp⟩

theorem onChart_frac (ha : a ∈ X.deg (n • s.deg)) : f.onChart s (s.frac n a) = (f.form s).frac n (f.ring a) :=
  ((f.form s).eq_frac_iff (by simpa using f.map_mem ha)).2 (f.chartTo_spec s _ ha)

def chartAlg {Y : Variety k} (f : Map Y X) [f.Linear] (s : X.Form) {t : Y.Form} (h : ∃ m, f.ring s.val ∣ t.val ^ m) : s.Chart →ₐ[k] t.Chart :=
  ⟨f.chartTo s h, f.chartTo_algebraMap s h⟩

end Map
end RamanujanBound.Variety
