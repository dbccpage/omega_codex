import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionAction

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Δ : Type}

variable (K 𝒰 X Δ) in
structure Germs where
  sites : Set Site
  countable : sites.Countable
  copies : I → ℕ
  tendsto_copies : Tendsto copies 𝒰 atTop
  near : Filter (I × X × X)
  Rel : I → Set X → Δ → Δ → ℝ → Bop K → Bop K → Prop
  isRel (i O D E) : Stage.IsRel sites (Rel i O D E)
  rel_subset {i O P D E t u v} : Rel i O D E t u v → P ⊆ O → Rel i P D E t u v
  rel_refl (i O D t u) : Rel i O D D t u u
  rel_symm {i O D E t u v} : Rel i O D E t u v → Rel i O E D t v u
  rel_trans {i O D E F t u v w} : Rel i O D E t u v → Rel i O E F t v w → Rel i O D F t u w
  rel_perm {i O D E t u v} {g : Equiv.Perm Site} : Rel i O D E t u v → (∀ s ∈ sites, g s = s) → Rel i O D E t (g • u) (g • v)

namespace Germs
variable (Z : Germs K 𝒰 X Δ)

def Weak (i : I) (O : Set X) (D E : Δ) (t ε : ℝ) (u v : Bop K) : Prop :=
  ∃ m : Bop K, m.On Z.sitesᶜ ∧ Deep 0 m ∧ (1 - m).rank ≤ ε ∧ Z.Rel i O D E t (m * u) (m * v)

namespace Weak
variable {Z} {i : I} {O P : Set X} {D E F D' E' : Δ} {r s t ε δ : ℝ} {u v u' v' w c : Bop K}

theorem of_rel (h : Z.Rel i O D E t u v) (p : 0 ≤ ε) : Z.Weak i O D E t ε u v := ⟨1, by simp, .one, by simpa, by simpa⟩

theorem mono : Z.Weak i O D E t δ u v → P ⊆ O → δ ≤ ε → Z.Weak i P D E t ε u v
  | ⟨m, o, d, r, h⟩, l, e => ⟨m, o, d, r.trans e, Z.rel_subset h l⟩

protected theorem symm : Z.Weak i O D E t ε u v → Z.Weak i O E D t ε v u | ⟨m, o, d, r, h⟩ => ⟨m, o, d, r, Z.rel_symm h⟩

theorem right : Z.Weak i O D E t ε u v → Deep s c → r ≤ t + s → Z.Weak i O D E r ε (u * c) (v * c)
  | ⟨m, o, d, r, h⟩, k, l => ⟨m, o, d, r, by simpa only [mul_assoc] using (Z.isRel ..).right h k l⟩

theorem left : Z.Weak i O D E t ε u v → Deep s c → c.On Z.sitesᶜ → r ≤ t + s → Z.Weak i O D E r ε (c * u) (c * v)
  | ⟨m, o, _, r, h⟩, k, p, l =>
    let ⟨e, x, y, z, w⟩ := exists_absorb Z.countable p o
    ⟨e, x, y, z.trans r, by simpa only [← mul_assoc, w] using (Z.isRel ..).left h (y.mul k (zero_add _).ge) (x.mul p) l⟩

theorem both : Z.Weak i O D E t ε u v → Z.Weak i O D' E' t δ u' v' → ∃ m : Bop K, m.On Z.sitesᶜ ∧ Deep 0 m ∧ (1 - m).rank ≤ ε + δ ∧
    Z.Rel i O D E t (m * u) (m * v) ∧ Z.Rel i O D' E' t (m * u') (m * v')
  | ⟨m, o, d, r, h⟩, ⟨m', o', d', r', h'⟩ => by
    obtain ⟨e, x, y, z, w⟩ := exists_absorb Z.countable o' o
    have q := y.mul d' (zero_add _).ge
    refine ⟨_, x.mul o', q, ?_, ?_, ?_⟩
    · grw [show 1 - e * m' = 1 - e + e * (1 - m') by simp [mul_sub], rank_add_le, rank_mul_le_right, z, r, r']
    · simpa only [← mul_assoc, w] using (Z.isRel ..).left h q (x.mul o') (add_zero _).ge
    · simpa only [mul_assoc] using (Z.isRel ..).left h' y x (add_zero _).ge

protected theorem add (h : Z.Weak i O D E t ε u v) (k : Z.Weak i O D E t δ u' v') : Z.Weak i O D E t (ε + δ) (u + u') (v + v') :=
  let ⟨m, o, d, r, h, k⟩ := h.both k; ⟨m, o, d, r, by simpa only [mul_add] using (Z.isRel ..).add h k⟩

protected theorem trans (h : Z.Weak i O D E t ε u v) (k : Z.Weak i O E F t δ v w) : Z.Weak i O D F t (ε + δ) u w :=
  let ⟨m, o, d, r, h, k⟩ := h.both k; ⟨m, o, d, r, Z.rel_trans h k⟩

protected theorem perm {g : Equiv.Perm Site} (f : ∀ s ∈ Z.sites, g s = s) : Z.Weak i O D E t ε u v → Z.Weak i O D E t ε (g • u) (g • v)
  | ⟨m, o, d, r, h⟩ => ⟨g • m, by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix f] using o.perm g, d.perm g,
      by rwa [← rank_perm g, smul_sub, smul_one] at r, by simpa using Z.rel_perm h f⟩

end Weak

def Like (N : Set (I × X × X)) (x : I → X) (D E : I → Δ) (u v : I → Bop K) : Prop :=
  ∀ t, ∀ ε > 0, ∀ᶠ i in 𝒰, Z.Weak i {y | (i, x i, y) ∈ N} (D i) (E i) t ε (u i) (v i)

variable {N M : Set (I × X × X)} {D E F : I → Δ} {u v u' v' w c : I → Bop K}

namespace Like
variable {Z} {x : I → X}

protected theorem refl : Z.Like N x D D u u := fun _ _ p => .of_forall fun _ => .of_rel (Z.rel_refl ..) p.le
theorem mono (h : Z.Like N x D E u v) (l : M ⊆ N) : Z.Like M x D E u v := fun t ε p => (h t ε p).mono fun _ h => h.mono (fun _ m => l m) le_rfl
protected theorem symm (h : Z.Like N x D E u v) : Z.Like N x E D v u := fun t ε p => (h t ε p).mono fun _ => .symm

theorem right (h : Z.Like N x D E u v) {s : ℝ} (l : ∀ᶠ i in 𝒰, Deep s (c i)) : Z.Like N x D E (u * c) (v * c) := fun t ε p => by
  filter_upwards [h (t - s) ε p, l] with i h l using h.right l (by simp)

theorem trim (h : Z.Like N x D E u v) (t : Trim 𝒰 Z.copies c) : Z.Like N x D E (u * c) (v * c) := h.right (.of_forall t.deep)

theorem left (h : Z.Like N x D E u v) (l : Limited 𝒰 c) (o : ∀ i, (c i).On Z.sitesᶜ) : Z.Like N x D E (c * u) (c * v) := fun t ε p => by
  obtain ⟨s, l⟩ := l.exists_le
  filter_upwards [h (t - s) ε p, l] with i h l using h.left l (o i) (by simp)

protected theorem add (h : Z.Like N x D E u v) (k : Z.Like M x D E u' v') : Z.Like (N ∩ M) x D E (u + u') (v + v') := fun t ε p => by
  filter_upwards [h.mono (Set.inter_subset_left (t := M)) t _ (half_pos p), k.mono (Set.inter_subset_right (s := N)) t _ (half_pos p)] with i h k
  exact add_halves ε ▸ h.add k

protected theorem trans (h : Z.Like N x D E u v) (k : Z.Like M x E F v w) : Z.Like (N ∩ M) x D F u w := fun t ε p => by
  filter_upwards [h.mono (Set.inter_subset_left (t := M)) t _ (half_pos p), k.mono (Set.inter_subset_right (s := N)) t _ (half_pos p)] with i h k
  exact add_halves ε ▸ h.trans k

end Like

def Acts (P : Set (I → X)) (a : I → X → Bop K) (D E : I → Δ) (u v : I → Bop K) : Prop :=
  ∃ N ∈ Z.near, ∃ w, Trim 𝒰 Z.copies w ∧ ∀ x ∈ P, Z.Like N x D E ((fun i => a i (x i)) * (u * w)) (v * w)

namespace Acts
variable {Z} {P Q : Set (I → X)} {a b : I → X → Bop K} {D' E' : I → Δ}

theorem const (c u : I → Bop K) : Z.Acts P (fun i _ => c i) D D u (c * u) :=
  ⟨_, univ_mem, 1, .one, fun _ _ => by simpa only [mul_one] using Like.refl⟩

protected theorem refl : Z.Acts P 1 D D u u := by have := const (Z := Z) (P := P) (D := D) 1 u; rwa [one_mul] at this

theorem subset (l : Q ⊆ P) : Z.Acts P a D E u v → Z.Acts Q a D E u v | ⟨N, n, w, t, h⟩ => ⟨N, n, w, t, fun x m => h x (l m)⟩

protected theorem zero : Z.Acts P a D E 0 0 :=
  ⟨_, univ_mem, 1, .one, fun _ _ t _ p => .of_forall fun _ => .of_rel (by simpa using (Z.isRel ..).zero t) p.le⟩

theorem zero_left : Z.Acts P 0 D E u 0 := by simpa [Acts, ← Pi.zero_def] using Acts.zero (Z := Z) (P := P) (a := 0) (D := D) (E := E)

protected theorem symm : Z.Acts P 1 D E u v → Z.Acts P 1 E D v u
  | ⟨N, n, w, t, h⟩ => ⟨N, n, w, t, fun x m => by simpa [← Pi.one_def] using (h x m).symm⟩

theorem right (l : Limited 𝒰 c) : Z.Acts P a D E u v → Z.Acts P a D E (u * c) (v * c)
  | ⟨N, n, w, t, h⟩ =>
    let ⟨y, k, e⟩ := t.exists_absorb c
    ⟨N, n, y, k, fun x m => by simpa only [mul_assoc, e] using ((h x m).right l.exists_le.choose_spec).trim k⟩

theorem both : Z.Acts P a D E u v → Z.Acts P b D' E' u' v' → ∃ N ∈ Z.near, ∃ M ∈ Z.near, ∃ w, Trim 𝒰 Z.copies w ∧ ∀ x ∈ P,
    Z.Like N x D E ((fun i => a i (x i)) * (u * w)) (v * w) ∧ Z.Like M x D' E' ((fun i => b i (x i)) * (u' * w)) (v' * w)
  | ⟨N, n, w, t, h⟩, ⟨M, m, w', t', k⟩ =>
    let ⟨_, _, x, y, e⟩ := t.exists_common t'
    ⟨N, n, M, m, _, t'.mul y, fun z m => by simpa only [mul_assoc, e] using And.intro ((h z m).trim x) ((k z m).trim y)⟩

protected theorem add (h : Z.Acts P a D E u v) (k : Z.Acts P b D E u v') : Z.Acts P (a + b) D E u (v + v') :=
  let ⟨_, n, _, m, w, t, h⟩ := h.both k
  ⟨_, inter_mem n m, w, t, fun x m => by have := (h x m).1.add (h x m).2; simp only [← add_mul] at this; exact this⟩

theorem add_right (h : Z.Acts P a D E u v) (k : Z.Acts P a D E u' v') : Z.Acts P a D E (u + u') (v + v') :=
  let ⟨_, n, _, m, w, t, h⟩ := h.both k
  ⟨_, inter_mem n m, w, t, fun x m => by simpa only [add_mul, mul_add] using (h x m).1.add (h x m).2⟩

protected theorem mul (h : Z.Acts P a E F v v') (k : Z.Acts P b D E u v) (l : ∀ x ∈ P, Limited 𝒰 fun i => a i (x i))
    (o : ∀ i x, (a i x).On Z.sitesᶜ) : Z.Acts P (a * b) D F u v' := by
  obtain ⟨_, n, _, m, w, t, h⟩ := k.both h
  refine ⟨_, inter_mem n m, w, t, fun x m => ?_⟩
  have := ((h x m).1.left (l x m) fun _ => o ..).trans (h x m).2
  rwa [← mul_assoc] at this

protected theorem trans (k : Z.Acts P b D E u v) (h : Z.Acts P 1 E F v v') : Z.Acts P b D F u v' := by
  simpa using h.mul k (fun _ _ => .const 1) (by simp)

protected theorem neg (h : Z.Acts P a D E u v) : Z.Acts P (-a) D E u (-v) := by
  have := (const (-1) v).mul h (fun _ _ => .const (-1)) fun _ _ => .neg (a := 1) (by simp)
  rwa [show (fun i (_ : X) => (-1 : I → Bop K) i) = -1 from rfl, neg_one_mul, neg_one_mul] at this

theorem perms {g : I → Equiv.Perm Site} (f : ∀ i, ∀ s ∈ Z.sites, g i s = s) : Z.Acts P a D E u v → Z.Acts P (g • a) D E (g • u) (g • v)
  | ⟨N, n, _, t, h⟩ => ⟨N, n, _, t.perm g, fun x m t ε p => (h x m t ε p).mono fun i h => by simpa using h.perm (f i)⟩

protected theorem perm {g : Equiv.Perm Site} (f : ∀ s ∈ Z.sites, g s = s) : Z.Acts P a D E u v → Z.Acts P (g • a) D E (g • u) (g • v) := perms fun _ => f

end Acts
end Germs
end SteinbergForms.Filling
