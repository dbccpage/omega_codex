import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.Sheaf

noncomputable section

namespace RamanujanBound.Formal.Example

open TopologicalSpace Filter Topology Variety

variable {k : Type} [Field k] {X : Variety k} {I : Ideal X.A} {s : X.Form} {a : X.A} {M N : ℕ} {x : Pt I} {U V : Opens (Pt I)} {f : Sec U}
  {w : X.G ≃+ ℤ} {n : ℤ}

def fil (U : Opens (Pt I)) (N : ℕ) : Ideal (Sec U) := ⨅ (x) (h : x ∈ U), (small x N).comap (germ h)

theorem mem_fil : f ∈ fil U N ↔ ∀ x (h : x ∈ U), germ h f ∈ small x N := by simp [fil]

theorem fil_anti (l : M ≤ N) : fil U N ≤ fil U M := fun _ m => mem_fil.2 fun x h => small_anti l (mem_fil.1 m x h)

theorem res_mem_fil (l : V ≤ U) (m : f ∈ fil U N) : res l f ∈ fil V N := mem_fil.2 fun x h => mem_fil.1 m x (l h)

theorem toSec_mem_fil (h : a ∈ I ^ N) : toSec U a ∈ fil U N := mem_fil.2 fun _ _ => algebraMap_mem_small.2 (Point.le_near h)

theorem pow_le_fil : I.map (toSec U) ^ N ≤ fil U N := by
  rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 fun _ => toSec_mem_fil

variable (w) in
theorem exists_inv (l : U ≤ opens I s) : ∃ v ∈ piece w U (-w s.deg), toSec U s.val * v = 1 := by
  choose v e using fun x : U => (isUnit_stalk (l x.2)).exists_right_inv
  have : IsSection (w.symm (-w s.deg)) v := fun N x h => ⟨s, l h, 1, by simpa using X.one_mem, .of_forall fun y h => by simp [e ⟨y, h⟩]⟩
  exact ⟨this.sec, this, Sec.ext fun x h => e ⟨x, h⟩⟩

theorem exists_limit_deg {f : ℕ → Sec U} (m : ∀ N, f N ∈ piece w U n) (h : ∀ M N, M ≤ N → f N - f M ∈ fil U M) :
    ∃ g ∈ piece w U n, ∀ N, g - f N ∈ fil U N := by
  choose g e using fun x : U => exists_limit (f := fun N => germ x.2 (f N)) fun M N l => mem_fil.1 (h M N l) x x.2
  have : IsSection (w.symm n) g := fun N x h => by
    obtain ⟨s, hs, a, ha, z⟩ := (mem_piece w).1 (m N) N x h
    refine ⟨s, hs, a, ha, z.mono fun y z h => ?_⟩
    simpa [mul_sub] using add_mem (Ideal.mul_mem_left _ (algebraMap X.A _ s.val) (e ⟨y, h⟩ N)) (z h)
  exact ⟨this.sec, this, fun N => mem_fil.2 fun x h => e ⟨x, h⟩ N⟩

variable [X.Projective] [X.Homog I]

instance : NoetherianSpace (Pt I) := IsInducing.subtypeVal.noetherianSpace

theorem exists_pow_mul_mem (hs : s.val ∈ X.irr.radical) (h : toSec (opens I s) a ∈ fil _ N) : ∃ m, s.val ^ m * a ∈ I ^ N :=
  exists_pow_mem (I := I) (N := N) (J := Submodule.comap (LinearMap.toSpanSingleton X.A X.A a) (I ^ N)) hs (fun _ => Ideal.mul_mem_right _ _)
    fun x m => algebraMap_mem_small.1 (mem_fil.1 h x m)

theorem exists_pow_mem_fil (m : f ∈ piece w U n) (z : ∀ y ∈ opens I s, ∀ h : y ∈ U, germ h f ∈ small y N) : ∃ m, toSec U s.val ^ m * f ∈ fil U N := by
  suffices ∀ᶠ m : ℕ in atTop, ∀ y ∈ (U : Set (Pt I)), ∀ h : y ∈ U, germ h (toSec U s.val ^ m * f) ∈ small y N from
    this.exists.imp fun m z => mem_fil.2 fun y h => z y h h
  refine (NoetherianSpace.isCompact (U : Set (Pt I))).induction_on (p := fun S => ∀ᶠ m : ℕ in atTop, ∀ y ∈ S, ∀ h : y ∈ U,
    germ h (toSec U s.val ^ m * f) ∈ small y N)
    (.of_forall nofun) (fun S T l h => h.mono fun _ h y m => h y (l m)) (fun S T a b => (a.and b).mono fun _ h y m => m.elim (h.1 y) (h.2 y)) fun x h => ?_
  obtain ⟨t, ht, a, -, e⟩ := (mem_piece w).1 m N x h
  obtain ⟨u, irr, hu, e⟩ := exists_opens ((U.2.eventually_mem h).and (((opens I t).2.eventually_mem ht).and e))
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, germ_toSec, sub_eq_zero] at e z ⊢
  obtain ⟨m, l⟩ := exists_pow_mul_mem (I := I) (s := u * s) (a := a) (N := N) (Ideal.le_radical (Ideal.mul_mem_right _ _ irr)) <|
    mem_fil.2 fun y h => by
      have ⟨a, b⟩ := (opens_mul u s).le h
      rw [← Ideal.Quotient.eq_zero_iff_mem, germ_toSec, ← (e y a).2.2 (e y a).1, z y b, mul_zero]
  refine ⟨opens I u, nhdsWithin_le_nhds ((opens I u).2.mem_nhds hu), eventually_atTop.2 ⟨m, fun i le y hy h => ?_⟩⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  have l := Ideal.Quotient.eq_zero_iff_mem.2 ((algebraMap_mem_small (x := y)).2 (Point.le_near l))
  refine ((((isUnit_stalk hy).pow m).mul (isUnit_stalk (e y hy).2.1)).map (Ideal.Quotient.mk (small y N))).mul_right_eq_zero.1 ?_
  simp only [Form.val_mul, map_mul, map_pow, ← (e y hy).2.2 h] at l ⊢
  linear_combination Ideal.Quotient.mk (small y N) (algebraMap X.A _ s.val) ^ i * l

theorem exists_fraction_at (m : f ∈ piece w U n) (N : ℕ) (h : x ∈ U) :
    ∃ s, x ∈ opens I s ∧ ∃ a ∈ X.deg (w.symm n + s.deg), toSec U s.val * f - toSec U a ∈ fil U N := by
  obtain ⟨t, ht, a, ha, e⟩ := (mem_piece w).1 m N x h
  obtain ⟨u, -, hu, e⟩ := exists_opens e
  obtain ⟨m, e⟩ := exists_pow_mem_fil (sub_mem (SetLike.mul_mem_graded (toSec_mem w t.mem) m) (by simpa [add_comm] using toSec_mem (U := U) w ha)) e
  exact ⟨u ^ m * t, x.1.isPrime.mul_notMem (mt (x.1.isPrime.mem_of_pow_mem m) hu) ht, _, X.mul_mem (u ^ m).mem ha (add_left_comm ..),
    by simpa [mul_sub, mul_assoc] using e⟩

theorem exists_fraction (hs : s.val ∈ X.irr.radical) (l : opens I s ≤ U) (m : f ∈ piece w U n) (N : ℕ) :
    ∃ m : ℕ, ∃ a ∈ X.deg (w.symm n + m • s.deg), toSec U s.val ^ m * f - toSec U a ∈ fil U N := by
  let S : AddSubmonoid X.A :=
    { carrier := {b | ∀ g, ∃ a ∈ X.deg (w.symm n + g), toSec U (X.O.proj g b) * f - toSec U a ∈ fil U N}
      zero_mem' _ := ⟨0, zero_mem _, by simp⟩
      add_mem' p q g := let ⟨a, ha, p⟩ := p g; let ⟨b, hb, q⟩ := q g; ⟨_, add_mem ha hb, by simpa [add_mul, add_sub_add_comm] using add_mem p q⟩ }
  let J : Ideal X.A := ⟨S, X.O.induction (fun d c hc b h g => (h (g - d)).elim fun a ⟨ha, e⟩ =>
    ⟨_, X.mul_mem hc ha, by rw [X.O.proj_smul hc]; simpa [mul_sub, mul_assoc] using Ideal.mul_mem_left _ (toSec U c) e⟩)
    fun c d p q b h => by rw [add_smul]; exact S.add_mem (p h) (q h)⟩
  have mem (u : X.Form) (h : ∃ a ∈ X.deg (w.symm n + u.deg), toSec U u.val * f - toSec U a ∈ fil U N) : u.val ∈ J := fun g => by
    rw [X.O.proj_eq_ite u.mem]
    split_ifs with e
    exacts [e ▸ h, ⟨0, zero_mem _, by simp⟩]
  obtain ⟨i, h⟩ := exists_pow_mem (I := I) (J := J) (N := N) hs
    (le_of_forms fun u h => mem u ⟨0, zero_mem _, by simpa using Ideal.mul_mem_right f _ (toSec_mem_fil h)⟩)
    fun x h => (exists_fraction_at m N (l h)).imp fun u h => ⟨h.1, mem u h.2⟩
  exact ⟨i, by simpa [X.O.proj_of_mem (X.pow_mem s.mem i)] using h (i • s.deg)⟩

end RamanujanBound.Formal.Example
