import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic

noncomputable section
namespace RamanujanBound.Variety
open Filter
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N]
  [Module Y.A N] {I : Ideal X.A}

namespace Map
variable (f : Map Y X) (u : M →ₛₗ[f.ring] N) {J : Ideal Y.A}

theorem exists_approx (F : X.formal M I) (n : ℕ) (y : Y.Point) : ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ ∃ m, X.Approx F n s.val m :=
  (X.exists_approx F n (f.pt y)).imp fun s e => ⟨mt (f.mem_pt s.mem).2 e.1, e.2⟩

variable [IsNoetherianRing X.A] [Y.Homog J] (h : Y.zeros J ⊆ Y.zeros (I.map f.ring))

include h in
theorem exists_near (n : ℕ) : ∃ n' : ℕ, ∀ (y : Y.Point), ∀ m ∈ (f.pt y).near (I ^ n' • ⊤), u m ∈ y.near (J ^ n • ⊤) := by
  obtain ⟨c, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (zeros_subset_iff.1 h) ((Ideal.FG.map (IsNoetherian.noetherian I) _).mul Y.irr_fg)
  refine ⟨c * n, fun y m ⟨t, ht, e⟩ => Point.near_of_smul (s := f.form t) (mt (f.mem_pt t.mem).2 ht) ?_⟩
  obtain ⟨s, hs, o⟩ := y.exists_form
  rw [form_val, ← map_smulₛₗ]
  refine Submodule.smul_le (P := .comap u (y.near _)) |>.2 (fun a ha m _ => ⟨s ^ (c * n), fun c => o (y.isPrime.mem_of_pow_mem _ c), ?_⟩) e
  rw [map_smulₛₗ, smul_comm, ← mul_smul]
  refine Submodule.smul_mem_smul (Ideal.pow_right_mono l n ?_) trivial
  rw [← pow_mul, mul_pow, ← Ideal.map_pow]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) (Ideal.pow_mem_pow hs _)

include h in
theorem exists_formal (F : X.formal M I) : ∃ G : Y.formal N J, ∀ n, ∀ᶠ n' in atTop, ∀ a m, X.Approx F n' a m → Y.Approx G n (f.ring a) (u m) := by
  choose ν e using f.exists_near u h
  refine (Y.exists_formal (I := J) (fun n b p => ∃ a m, X.Approx F (ν n) a m ∧ f.ring a = b ∧ u m = p) (fun n y _ => ?_) ?_).imp
    fun G e n => (eventually_ge_atTop (ν n)).mono fun _ l a m r => e n _ _ ⟨a, m, r.mono l, rfl, rfl⟩
  · obtain ⟨s, hs, m, r⟩ := f.exists_approx F (ν n) y
    exact ⟨f.form s, hs, _, _, m, r, rfl, rfl⟩
  · rintro n n' _ _ _ _ le ⟨a, m, r, rfl, rfl⟩ ⟨b, m', r', rfl, rfl⟩ y -
    obtain o | o := le_total (ν n) (ν n')
    · simpa using e n y _ (r.compat (r'.mono o) _)
    · exact Point.near_mono (Lefschetz₂.pow_smul_anti le) (by simpa using e n' y _ ((r.mono o).compat r' _))

private theorem choose_eq {F : X.formal M I} {G : Y.formal N J}
    (H : ∀ n, ∀ y : Y.Point, ∀ᶠ n' in atTop, ∃ s : X.Form, f.ring s.val ∉ y.ideal ∧ ∃ m, X.Approx F n' s.val m ∧ Y.Approx G n (f.ring s.val) (u m)) :
    (f.exists_formal u h F).choose = G := formal_ext fun n y _ => by
  obtain ⟨n', e, s, hs, m, a, b⟩ := (((f.exists_formal u h F).choose_spec n).and (H n y)).exists
  exact ⟨f.form s, hs, _, e _ _ a, b⟩

def formal : X.formal M I →ₛₗ[f.ring] Y.formal N J where
  toFun F := (f.exists_formal u h F).choose
  map_add' F G := f.choose_eq u h fun n y => by
    filter_upwards [(f.exists_formal u h F).choose_spec n, (f.exists_formal u h G).choose_spec n] with n' e e'
    obtain ⟨⟨s, hs, m, a⟩, t, ht, m', b⟩ := And.intro (f.exists_approx F n' y) (f.exists_approx G n' y)
    have a := a.mul_right t.val
    have b := b.mul_left s.val
    exact ⟨s * t, by simpa using y.isPrime.mul_notMem hs ht, _, a.add b, map_add u .. ▸ (e _ _ a).add (e' _ _ b)⟩
  map_smul' c F := f.choose_eq u h fun n y => ((f.exists_formal u h F).choose_spec n).mono fun n' e =>
    (f.exists_approx F n' y).imp fun s ⟨hs, m, a⟩ => ⟨hs, _, a.smul c, map_smulₛₗ u c m ▸ (e _ _ a).smul _⟩

theorem formal_approx (F : X.formal M I) (n : ℕ) : ∀ᶠ n' in atTop, ∀ a m, X.Approx F n' a m → Y.Approx (f.formal u h F) n (f.ring a) (u m) :=
  (f.exists_formal u h F).choose_spec n

@[simp] theorem formal_toFormal (m : M) : f.formal u h (X.toFormal M I m) = Y.toFormal N J (u m) :=
  f.choose_eq u h fun n y => .of_forall fun _ => ⟨1, by simpa using y.ideal.one_notMem, _, approx_toFormal .., map_smulₛₗ u _ m ▸ approx_toFormal ..⟩

theorem formal_mem [X.Homog I] {M : X.Mod} {N : Y.Mod} (u : M →ₛₗ[f.ring] N) (hu : ∀ g, ∀ m ∈ M.deg g, u m ∈ N.deg (f.deg g)) {g : X.G}
    {F : X.formal M I} (hF : F ∈ M.formalDeg I g) : f.formal u h F ∈ N.formalDeg J (f.deg g) := Mod.mem_formalDeg fun n y _ => by
  obtain ⟨n', e⟩ := (f.formal_approx u h F n).exists
  obtain ⟨s, hs, m, hm, a⟩ := Mod.exists_approx hF n' (f.pt y)
  exact ⟨f.form s, mt (f.mem_pt s.mem).2 hs, u m, by simpa using hu _ m hm, e _ _ a⟩

end Map

variable [IsNoetherianRing X.A] {J J' : Ideal X.A} [X.Homog J] [X.Homog J'] (h : X.zeros J ⊆ X.zeros I)

variable (X M) in
def resFormal : X.formal M I →ₗ[X.A] X.formal M J := (Map.id X).formal (LinearMap.id : M →ₗ[X.A] M) (by simpa using h)

theorem resFormal_approx (F : X.formal M I) (n : ℕ) : ∀ᶠ n' in atTop, ∀ a m, X.Approx F n' a m → X.Approx (X.resFormal M h F) n a m :=
  (Map.id X).formal_approx ..

@[simp] theorem resFormal_toFormal (m : M) : X.resFormal M h (X.toFormal M I m) = X.toFormal M J m := (Map.id X).formal_toFormal ..

@[simp] theorem resFormal_self (F : X.formal M J) : X.resFormal M subset_rfl F = F := formal_ext fun n x _ => by
  obtain ⟨n', l, e⟩ := ((eventually_ge_atTop n).and (resFormal_approx subset_rfl F n)).exists
  exact (exists_approx F n' x).imp fun s ⟨hs, m, a⟩ => ⟨hs, m, e _ _ a, a.mono l⟩

@[simp] theorem resFormal_resFormal (h' : X.zeros J' ⊆ X.zeros J) (F : X.formal M I) :
    X.resFormal M h' (X.resFormal M h F) = X.resFormal M (h'.trans h) F := formal_ext fun n x _ => by
  obtain ⟨n', e⟩ := (resFormal_approx h' (X.resFormal M h F) n).exists
  obtain ⟨r, e', e''⟩ := ((resFormal_approx h F n').and (resFormal_approx (h'.trans h) F n)).exists
  exact (exists_approx F r x).imp fun s ⟨hs, m, a⟩ => ⟨hs, m, e _ _ (e' _ _ a), e'' _ _ a⟩

variable [X.Homog I]

theorem resFormal_bijective (h : X.zeros J = X.zeros I) : Function.Bijective (X.resFormal M h.le) :=
  Function.bijective_iff_has_inverse.2 ⟨X.resFormal M h.ge, fun _ => by simp, fun _ => by simp⟩

theorem Mod.resFormal_mem {M : X.Mod} {g : X.G} {F : X.formal M I} (hF : F ∈ M.formalDeg I g) : X.resFormal M h F ∈ M.formalDeg J g :=
  (Map.id X).formal_mem _ _ (fun _ _ h => h) hF

theorem Mod.LocalWeakLefschetz.of_zeros_eq {M : X.Mod} (w : M.LocalWeakLefschetz I) (h : X.zeros I = X.zeros J) : M.LocalWeakLefschetz J := fun g x z =>
  (w g x (h.ge z)).imp fun s e => ⟨e.1, fun F hF => (e.2 _ (Mod.resFormal_mem h.le hF)).imp fun m e => by simpa using congr(X.resFormal M h.ge $e)⟩

theorem WeakLefschetz₃.of_zeros_eq (w : X.WeakLefschetz₃ I) (h : X.zeros I = X.zeros J) : X.WeakLefschetz₃ J := ⟨h ▸ w.nonempty, w.out.of_zeros_eq h⟩

end RamanujanBound.Variety
