import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic

noncomputable section
namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] {X : Variety k} {M : Type} [AddCommGroup M] [Module X.A M] {I : Ideal X.A} [X.Homog I] {n : ℕ} {a b c d : X.A}

namespace Lefschetz₂
variable (F F' : X.formal X.A I) (G G' : X.formal M I)

theorem exists_smul : ∃ H : X.formal M I, ∀ n a b c m, X.Approx F n a c → X.Approx G n b m → X.Approx H n (a * b) (c • m) := by
  refine (X.exists_formal (I := I) (fun n d p => ∃ a b c m, X.Approx F n a c ∧ X.Approx G n b m ∧ a * b = d ∧ c • m = p) (fun n x _ => ?_) ?_).imp
    fun H e n a b c m r r' => e n _ _ ⟨a, b, c, m, r, r', rfl, rfl⟩
  · obtain ⟨⟨s, hs, c, r⟩, t, ht, m, r'⟩ := And.intro (exists_approx F n x) (exists_approx G n x)
    exact ⟨s * t, x.isPrime.mul_notMem hs ht, _, _, _, c, m, r, r', rfl, rfl⟩
  · rintro n n' _ _ _ _ l ⟨a, b, c, m, p, q, rfl, rfl⟩ ⟨a', b', c', m', p', q', rfl, rfl⟩ x -
    have := Point.map_near (p.compat (p'.mono l) x) (.toSpanSingleton X.A M (b' • m)) fun _ h =>
      Point.le_near (S := I ^ n • ⊤) (Submodule.smul_top_le_comap_smul_top (I ^ n) (.toSpanSingleton X.A M (b' • m)) h)
    convert add_mem this (Submodule.smul_mem _ (a * c') (q.compat (q'.mono l) x)) using 1
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
    module

def smul : X.formal M I := (exists_smul F G).choose

variable {F G} in
theorem approx_smul {m : M} (h : X.Approx F n a c) (h' : X.Approx G n b m) : X.Approx (smul F G) n (a * b) (c • m) :=
  (exists_smul F G).choose_spec _ _ _ _ _ h h'

theorem toFormal_smul (a : X.A) : smul (X.toFormal _ I a) G = a • G := formal_ext fun n x _ =>
  (exists_approx G n x).imp fun s ⟨hs, m, r⟩ => ⟨hs, _, by simpa using approx_smul (approx_toFormal a n 1) r, r.smul a⟩

protected theorem smul_comm : smul F F' = smul F' F := formal_ext fun n x _ => by
  obtain ⟨⟨s, hs, c, r⟩, t, ht, m, r'⟩ := And.intro (exists_approx F n x) (exists_approx F' n x)
  exact ⟨s * t, x.isPrime.mul_notMem hs ht, _, approx_smul r r', by simpa [mul_comm] using approx_smul r' r⟩

protected theorem smul_assoc : smul (smul F F') G = smul F (smul F' G) := formal_ext fun n x _ => by
  obtain ⟨⟨s, hs, c, p⟩, t, ht, d, q⟩ := And.intro (exists_approx F n x) (exists_approx F' n x)
  obtain ⟨u, hu, m, r⟩ := exists_approx G n x
  exact ⟨s * t * u, x.isPrime.mul_notMem (x.isPrime.mul_notMem hs ht) hu, _, approx_smul (approx_smul p q) r,
    by simpa [mul_assoc, mul_smul] using approx_smul p (approx_smul q r)⟩

protected theorem smul_add : smul F (G + G') = smul F G + smul F G' := formal_ext fun n x _ => by
  obtain ⟨⟨s, hs, c, p⟩, t, ht, d, q⟩ := And.intro (exists_approx G n x) (exists_approx G' n x)
  obtain ⟨u, hu, m, r⟩ := exists_approx F n x
  have p := p.mul_right t.val
  have q := q.mul_left s.val
  exact ⟨u * (s * t), x.isPrime.mul_notMem hu (x.isPrime.mul_notMem hs ht), _, approx_smul r (p.add q),
    by simpa using (approx_smul r p).add (approx_smul r q)⟩

end Lefschetz₂

instance : CommRing (X.formal X.A I) where
  __ := (inferInstance : AddCommGroup (X.formal X.A I))
  mul := Lefschetz₂.smul
  one := X.toFormal _ I 1
  mul_assoc := Lefschetz₂.smul_assoc
  mul_comm := Lefschetz₂.smul_comm
  one_mul F := (Lefschetz₂.toFormal_smul F 1).trans (one_smul ..)
  mul_one F := (Lefschetz₂.smul_comm ..).trans <| (Lefschetz₂.toFormal_smul F 1).trans (one_smul ..)
  zero_mul F := show Lefschetz₂.smul 0 F = 0 by simpa using Lefschetz₂.toFormal_smul F 0
  mul_zero F := (Lefschetz₂.smul_comm ..).trans (by simpa using Lefschetz₂.toFormal_smul F 0)
  left_distrib := Lefschetz₂.smul_add
  right_distrib F G H := show Lefschetz₂.smul _ H = Lefschetz₂.smul F H + Lefschetz₂.smul G H by simp only [Lefschetz₂.smul_comm _ H, Lefschetz₂.smul_add]

variable {F G : X.formal X.A I}

theorem Approx.mul (h : X.Approx F n a c) (h' : X.Approx G n b d) : X.Approx (F * G) n (a * b) (c * d) := Lefschetz₂.approx_smul h h'

theorem toFormal_mul_eq_smul (a : X.A) (F : X.formal X.A I) : X.toFormal _ I a * F = a • F := Lefschetz₂.toFormal_smul F a

instance : Algebra X.A (X.formal X.A I) := .ofModule (fun _ _ _ => by simp only [← toFormal_mul_eq_smul, mul_assoc])
  fun _ _ _ => by simp only [← toFormal_mul_eq_smul, mul_left_comm]

instance : Algebra k (X.formal X.A I) := .ofModule (fun c => smul_mul_assoc (algebraMap k X.A c)) fun c => mul_smul_comm (algebraMap k X.A c)

theorem algebraMap_formal (a : X.A) : algebraMap X.A (X.formal X.A I) a = X.toFormal _ I a := by
  rw [Algebra.algebraMap_eq_smul_one, ← toFormal_mul_eq_smul, mul_one]

instance : SetLike.GradedMonoid (X.O.formalDeg I) where
  one_mem := Mod.toFormal_mem (M := X.O) X.one_mem
  mul_mem g h F G hF hG := Mod.mem_formalDeg fun n x _ => by
    obtain ⟨⟨s, hs, c, hc, p⟩, t, ht, d, hd, q⟩ := And.intro (Mod.exists_approx hF n x) (Mod.exists_approx hG n x)
    exact ⟨s * t, x.isPrime.mul_notMem hs ht, _, X.mul_mem hc hd (add_add_add_comm ..), p.mul q⟩

end RamanujanBound.Variety
