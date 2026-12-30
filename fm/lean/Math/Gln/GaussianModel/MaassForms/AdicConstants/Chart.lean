import Gln.GaussianModel.MaassForms.AdicConstants.Defs

noncomputable section
namespace Maass.Chart
open Filter GaussianFoundations Set

variable {σ : Scale} {ι κ : σ → Type} {R : Chart ι} {R' : Chart κ} {i : σ} {u v u' v' : ι i} {x y : σ.BasisConfiguration i} {A B : Type*} [Zero A] [Zero B]

theorem Links.unique : R.Links u v x y → R.Links u' v' x y → u = u' ∧ v = v'
  | ⟨_, _, a, b⟩, ⟨_, _, a', b'⟩ => ⟨(R.inj (a.symm.trans a')).1, (R.inj (b.symm.trans b')).1⟩

theorem Links.kernel (h : R.Links u v x y) (a : ∀ i, Matrix (ι i) (ι i) A) : R.kernel a i x y = a i u v := by
  have e : ∃ p : ι i × ι i, R.Links p.1 p.2 x y := ⟨(u, v), h⟩
  rw [Chart.kernel, dite_eq_left e, (e.choose_spec.unique h).1, (e.choose_spec.unique h).2]

theorem kernel_eq_zero {a : ∀ i, Matrix (ι i) (ι i) A} (h : ∀ u v, R.Links u v x y → a i u v = 0) : R.kernel a i x y = 0 := by
  unfold kernel; split_ifs with e; exacts [h _ _ e.choose_spec, rfl]

theorem kernel_eq {a : ∀ i, Matrix (ι i) (ι i) A} {b : ∀ i, Matrix (κ i) (κ i) A} (e : ∀ i, κ i → ι i)
    (links : ∀ i u v x y, R'.Links u v x y ↔ R.Links (e i u) (e i v) x y) (same : ∀ i u v, a i (e i u) (e i v) = b i u v)
    (zero : ∀ i u v, a i u v ≠ 0 → u ∈ range (e i) ∧ v ∈ range (e i)) : R'.kernel b = R.kernel a := by
  ext i x y
  by_cases! h : ∃ u v, R'.Links u v x y
  · obtain ⟨u, v, h⟩ := h; rw [h.kernel, ((links ..).1 h).kernel, same]
  rw [kernel_eq_zero fun u v l => (h u v l).elim, kernel_eq_zero fun u v l => by_contra fun n => ?_]
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := zero i u v n
  exact h u v ((links ..).2 l)

theorem kernel_map (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) A) (f : σ → A → B) (z : ∀ i, f i 0 = 0) :
    (R.kernel fun i => (a i).map (f i)) = fun i x y => f i (R.kernel a i x y) := by
  ext i x y; unfold kernel; split <;> simp [z]

open Classical in
theorem kernel_one [One A] [∀ i, DecidableEq (ι i)] (R : Chart ι) :
    R.kernel (fun _ => 1) i x y = if x = y ∧ ∃ u c, EqOn x (R.emb i u c) R.sites then (1 : A) else 0 := by
  split_ifs with h
  · obtain ⟨rfl, u, c, e⟩ := h; rw [Links.kernel ⟨fun _ _ => rfl, c, e, e⟩]; simp
  refine kernel_eq_zero fun u v ⟨o, c, a, b⟩ => Matrix.one_apply_ne fun e => h ⟨funext fun s => ?_, u, c, a⟩
  by_cases m : s ∈ R.sites; exacts [(a m).trans (e ▸ b m).symm, o m]

theorem links_tens {d} {u v : ι i × κ i} : (R.tens R' d).Links u v x y ↔ EqOn x y (↑R.sites ∪ ↑R'.sites)ᶜ ∧
    (∃ c, EqOn x (R.emb i u.1 c) R.sites ∧ EqOn y (R.emb i v.1 c) R.sites) ∧
      ∃ c, EqOn x (R'.emb i u.2 c) R'.sites ∧ EqOn y (R'.emb i v.2 c) R'.sites := by
  have (x : σ.BasisConfiguration i) u c : EqOn x ((R.tens R' d).emb i u c) (R.tens R' d).sites ↔ EqOn x (R.emb i u.1 c.1) R.sites ∧ EqOn x (R'.emb i u.2 c.2) R'.sites := by
    rw [tens_sites, Finset.coe_union, eqOn_union]
    exact and_congr (forall₂_congr fun s (m : s ∈ R.sites) => by simp [tens, m]) (forall₂_congr fun s m => by simp [tens, Finset.disjoint_right.1 d m])
  simp only [Links, this]
  exact and_congr (by simp) ⟨fun ⟨c, a, b⟩ => ⟨⟨c.1, a.1, b.1⟩, c.2, a.2, b.2⟩, fun ⟨⟨c, a⟩, e, b⟩ => ⟨(c, e), ⟨a.1, b.1⟩, a.2, b.2⟩⟩

theorem kernel_move (R : Chart ι) {g : Equiv.Perm Site} (h : ∀ s ∈ R.sites, g s = s) (a : ∀ i, Matrix (ι i) (ι i) A) : (R.move g).kernel a = R.kernel a := by
  have e : (R.move g).sites = R.sites := (Finset.image_congr h).trans Finset.image_id
  have (i) (x : σ.BasisConfiguration i) u c : EqOn x ((R.move g).emb i u c) R.sites ↔ EqOn x (R.emb i u c) R.sites :=
    forall₂_congr fun s m => by simp [move, g.symm_apply_eq.2 (h s m).symm]
  exact kernel_eq (fun _ u => u) (fun _ _ _ _ _ => by simp only [Links, e, this]; rfl) (by simp) (by simp)

variable (σ) in
@[simps sites] def full (S : Finset Site) : Chart fun i : σ => S → Fin (σ.base i) :=
  ⟨S, fun _ => Unit, fun i u _ s => if m : s ∈ S then u ⟨s, m⟩ else ⟨0, σ.base_pos i⟩, fun h => ⟨funext fun s => by simpa using h s.2, rfl⟩⟩

theorem kernel_full_one [One A] (S) : (full σ S).kernel (A := A) (fun _ => 1) = (unit σ).kernel fun _ => 1 := by
  ext i x y
  have a : ∃ u c, EqOn x ((full σ S).emb i u c) (full σ S).sites := ⟨(x ·), (), fun s (m : s ∈ S) => by simp [full, m]⟩
  have b : ∃ u c, EqOn x ((unit σ).emb i u c) (unit σ).sites := ⟨(), (), by simp⟩
  rw [kernel_one, kernel_one]; congr 1; exact propext (and_congr_right' (iff_of_true a b))

@[simps sites] def fst (R : Chart fun i => ι i × κ i) : Chart ι :=
  ⟨R.sites, fun i => κ i × R.Copy i, fun i u c => R.emb i (u, c.1) c.2, fun h => by have := R.inj h; grind⟩

theorem kernel_fst_one [One A] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι i × κ i)] (R : Chart fun i => ι i × κ i) :
    R.fst.kernel (A := A) (fun _ => 1) = R.kernel fun _ => 1 := by
  ext i x y; rw [kernel_one, kernel_one]; congr 1
  exact propext (and_congr_right' ⟨fun ⟨_, _, h⟩ => ⟨_, _, h⟩, fun ⟨u, c, h⟩ => ⟨u.1, (u.2, c), h⟩⟩)

end Maass.Chart

theorem Maass.Matrices.on_act {σ : Scale} {A : Type} [CommRing A] {Adm} {L : GaussianFoundations.Lin} [GaussianFoundations.Sited L] (𝓜 : Matrices σ A Adm L) {ι : σ → Type}
    (R : Chart ι) {a} (h : Adm a) : (GaussianFoundations.On R.sites).HasMap (𝓜.act (R.kernel a)) :=
  (GaussianFoundations.on_iff R.sites.countable_toSet).2 fun g e => by rw [𝓜.perm_act R g h, R.kernel_move e]
