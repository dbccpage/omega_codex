import Gln.GaussianModel.RankTwo.Leaf.Tube.Product
import Gln.GaussianModel.RankTwo.Leaf.Statements

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices Tube

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {𝓛 : Leaf 𝒜}

namespace Tube

theorem reindex_times {L : Lin} (A : L.Sub ι) (B : L.Sub Unit) : (A.left Unit ⊔ B.right ι).reindex (.prodPUnit ι) = A ⊔ B.pow ι := by
  rw [reindex_sup]; congr <;> ext <;> simp

theorem fn_inter {A : κ → Pt → F.Sub ι} (h : ∀ k, 𝓕.Fn (A k)) : 𝓕.Fn fun z => inter (A · z) := by
  suffices ∀ s : Finset κ, 𝓕.Fn fun z => s.inf (A · z) from this _
  refine Finset.cons_induction ⟨_, 𝓕.const ⊤⟩ fun k s _ ⟨_, f⟩ => ?_
  simp only [Finset.inf_cons]; exact ⟨_, 𝓕.inf (h k).choose_spec f⟩

theorem fn_times {A : Pt → F.Sub ι} {B : Pt → F.Sub κ} : 𝓕.Fn A → 𝓕.Fn B → 𝓕.Fn fun z => (A z).left κ ⊔ (B z).right ι
  | ⟨_, f⟩, ⟨_, g⟩ => by
    have ⟨_, f⟩ : 𝓕.Fn fun z => (A z).left κ := fn_inter fun _ => ⟨_, 𝓕.comap _ f⟩
    have ⟨_, g⟩ : 𝓕.Fn fun z => (B z).right ι := fn_inter fun _ => ⟨_, 𝓕.comap _ g⟩
    simp only [Lin.Sub.sup_eq_map]; exact ⟨_, 𝓕.map _ (𝓕.inf (𝓕.comap _ f) (𝓕.comap _ g))⟩

end Tube

namespace Heights
variable {H : Heights 𝓕} {A : Pt → F.Sub ι} {B : Pt → F.Sub κ} {η η' a b : ℝ} {S T : Set Site}

def Near (H : Heights 𝓕) (A : Pt → F.Sub ι) (η a : ℝ) : Prop := ∃ B, 𝓕.Fn B ∧ (∀ᶠ z in generic, dist (A z) (B z) ≤ η) ∧ H.ht B ≤ a

namespace Near

theorem of_le (f : 𝓕.Fn A) (e : 0 ≤ η) (l : H.ht A ≤ a) : H.Near A η a := ⟨A, f, by simp [e], l⟩

theorem mono : H.Near A η a → η ≤ η' → a ≤ b → H.Near A η' b
  | ⟨B, f, d, h⟩, l, l' => ⟨B, f, d.mono fun _ d => d.trans l, h.trans l'⟩

theorem nonneg : H.Near A η a → 0 ≤ η ∧ 0 ≤ a
  | ⟨_, f, d, h⟩ => ⟨dist_nonneg.trans d.exists.choose_spec, (H.nonneg f).trans h⟩

theorem min {A : Pt → F.Sub Unit} (h : H.Near A η a) (s : 𝓕.Size b A) : H.Near A η (min a b) :=
  min_rec' _ h (of_le ⟨b, s⟩ h.nonneg.1 (H.le_size s))

theorem comap (f : Mat κ ι) : H.Near A η a → H.Near (fun z => (A z).comap f) η a
  | ⟨_, ⟨b, s⟩, d, h⟩ => ⟨_, ⟨b, 𝓕.comap f s⟩, d.mono fun _ d => (dist_comap_le ..).trans d, (H.comap f ⟨b, s⟩).trans h⟩

theorem exists_off (h : H.Near A η a) (s : S.Countable) (t : T.Countable) (d : Disjoint T S) (o : ∀ z, On S (A z)) :
    ∃ (B : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ (∀ z, On U (B z)) ∧ 𝓕.Fn B ∧ (∀ᶠ z in generic, dist (A z) (B z) ≤ η) ∧ H.ht B ≤ a := by
  obtain ⟨B, ⟨b, f⟩, e, h⟩ := h
  obtain ⟨U, u, k⟩ := 𝓕.hasLim f
  obtain ⟨σ, x, y⟩ := exists_perm_disjoint s u t d
  refine ⟨_, _, u.image σ, y, fun z => On.image (k z) σ, ⟨b, 𝓕.perm σ f⟩, e.mono fun z e => ?_, (H.perm σ ⟨b, f⟩).trans h⟩
  rw [← On.fixed (o z) x]; simpa using e

theorem target_mem {B : Pt → F.Sub ι} : 𝓕.Fn A → 𝓕.Fn B → (∀ᶠ z in generic, dist (A z) (B z) ≤ η) → target B ∈ Set.Icc 0 (target A + η)
  | ⟨_, f⟩, ⟨_, g⟩, d => by
    have := le_of_tendsto ((𝓕.tendsto_rank f).sub (𝓕.tendsto_rank g)) (d.mono fun z d => (le_abs_self _).trans ((abs_rk_sub_le ..).trans d))
    exact ⟨sub_nonneg.2 (le_of_tendsto' (𝓕.tendsto_rank g) fun _ => rk_le_card _), by unfold target; linarith⟩

theorem mul (h : H.Near A η a) (h' : H.Near B η b) (f : 𝓕.Fn A) (f' : 𝓕.Fn B) (s : S.Countable) (t : T.Countable) (d : Disjoint S T)
    (o : ∀ z, On S (A z)) (o' : ∀ z, On T (B z)) :
    H.Near (fun z => (A z).left κ ⊔ (B z).right ι) ((Nat.card κ + Nat.card ι) * η) ((target B + η) * a + (target A + η) * b) := by
  obtain ⟨A', U, u, e, k, ⟨c, x⟩, n, l⟩ := h.exists_off s t d.symm o
  obtain ⟨B', U', -, e', k', ⟨c', x'⟩, n', l'⟩ := h'.exists_off t u e.symm o'
  have p := target_mem f ⟨c, x⟩ n
  have q := target_mem f' ⟨c', x'⟩ n'
  refine ⟨_, fn_times ⟨c, x⟩ ⟨c', x'⟩, ?_, (H.mul ⟨c, x⟩ ⟨c', x'⟩ k fun z => On.compl (k' z) e').trans (add_le_add
    (mul_le_mul q.2 l (H.nonneg ⟨c, x⟩) (q.1.trans q.2)) (mul_le_mul p.2 l' (H.nonneg ⟨c', x'⟩) (p.1.trans p.2)))⟩
  filter_upwards [n, n'] with z n n'
  grw [dist_sup_sup, dist_left, dist_right, n, n', add_mul]

end Near
end Heights

namespace Marked
variable (X Y : Marked 𝓛) (H : Heights 𝓛.toFunctions) {n n' : G → ℝ}

theorem size_fn (g) : 𝓛.Size X.size (X.fn g) := 𝓛.jets_size (X.isJets g)

theorem fn_fn (g) : 𝓛.Fn (X.fn g) := ⟨_, X.size_fn g⟩

@[simp] theorem target_fn (g) : target (X.fn g) = X.r g := by simp [← X.corank_fn, target, corank]

def Sharp (n : G → ℝ) : Prop := ∀ η > 0, ∀ᶠ g in long, H.Near (X.fn g) η (X.r g * n g + η)

variable {X Y}

theorem HasDegrees.sharp (h : X.HasDegrees n) {C : ℝ} (b : ∀ᶠ g in long, n g ≤ C) : X.Sharp H n := fun η e => by
  obtain ⟨v, M, m⟩ := H.move (C + η / 2) (half_pos e)
  filter_upwards [h _ (half_pos e) v M, b] with g h b
  obtain ⟨B, f, -, d, l⟩ := m _ _ ∅ (by linarith) (X.fn_fn g) h (by simp) fun z => by simpa using On.compl (X.on_fn g z) X.disjoint
  rw [X.corank_fn] at l
  exact Heights.Near.mono ⟨B, f, d, l⟩ (by linarith) (by nlinarith [(X.r_mem g).2])

theorem HasDegree.sharp {n : ℝ} (h : X.HasDegree n) : X.Sharp H fun _ => n := HasDegrees.sharp H h (.of_forall fun _ => le_rfl)

namespace Sharp
variable {H}

theorem mono (h : X.Sharp H n) (l : ∀ᶠ g in long, n g ≤ n' g) : X.Sharp H n' := fun η e => by
  filter_upwards [h η e, l] with g h l
  exact h.mono le_rfl (by grw [l]; exact (X.r_mem g).1)

theorem one : (one 𝓛).Sharp H fun _ => 0 := fun _ e => .of_forall fun g =>
  .of_le (fn_fn _ g) e.le ((H.le_size (size_fn _ g)).trans (by simp [e.le]))

theorem copy (h : X.Sharp H n) (σ k) : (X.copy σ k).Sharp H n := fun η e => (h η e).mono fun _ ⟨_, ⟨b, f⟩, d, l⟩ =>
  ⟨_, ⟨b, 𝓛.perm σ f⟩, by simpa using d, (H.perm σ ⟨b, f⟩).trans l⟩

theorem fresh (h : X.Sharp H n) {S : Set Site} (c : S.Countable) : (X.fresh c).Sharp H n := h.copy _ _

theorem mul (h : X.Sharp H n) (h' : Y.Sharp H n') (d) : (X.mul Y d).Sharp H fun g => n g + n' g := fun η e => by
  have t (c : ℝ) : ∀ᶠ δ in 𝓝[>] 0, c * δ < η := nhdsWithin_le_nhds ((continuous_const_mul c).tendsto' 0 0 (by simp) (gt_mem_nhds e))
  obtain ⟨δ, p, a, b⟩ := (eventually_mem_nhdsWithin.and ((t 2).and (t (2 + X.size + Y.size)))).exists
  replace p : 0 < δ := p
  filter_upwards [h δ p, h' δ p] with g h h'
  have := ((h.min (X.size_fn g)).mul (h'.min (Y.size_fn g)) (X.fn_fn g) (Y.fn_fn g) X.countable Y.countable d (X.on_fn g) (Y.on_fn g)).comap
    (.pull fun _ => ())
  have k (A B : F.Sub Unit) : (A.left Unit ⊔ B.right Unit).comap (.pull fun _ => ()) = A ⊔ B := (reindex_times ..).trans (by congr; ext; simp)
  simp only [k] at this
  refine this.mono (by norm_num; linarith) ?_
  have u := min_le_left (X.r g * n g + δ) X.size; have u' := min_le_right (X.r g * n g + δ) X.size
  have v := min_le_left (Y.r g * n' g + δ) Y.size; have v' := min_le_right (Y.r g * n' g + δ) Y.size
  have ⟨x, x'⟩ := X.r_mem g; have ⟨y, y'⟩ := Y.r_mem g
  simp only [target_fn, mul_r]; nlinarith

theorem times (h : X.Sharp H n) (h' : Y.Sharp H n') : (X.times Y).Sharp H fun g => n g + n' g := h.mul (h'.fresh _) _

theorem pow (h : X.Sharp H n) : ∀ k : ℕ, (X.pow k).Sharp H fun g => k * n g
  | 0 => one.mono (by simp)
  | k + 1 => (h.times (h.pow k)).mono (.of_forall fun g => by push_cast; linarith)

end Sharp
end Marked

namespace Place
variable (V : Place 𝓛.toFunctions K) (X Y : Marked 𝓛)

def tube (z : G × Pt) : K.Sub Unit := V.emb (X.fn z.1 z.2)

theorem on_tube (z) : On X.sites (V.tube X z) := V.emb.on (X.on_fn ..)

instance : HasLim (V.tube X) := .of_on X.countable (V.on_tube X)

theorem tube_lower (g z) (φ : Adele) : V.tube X (g * slide φ, z) = V.emb (X.fn g (z + ((φ : Angle), 0))) := by simp [tube, X.fn_lower]

@[simp] theorem tube_lower_int (g z) (a : FldInt) : V.tube X (g * slide (a : Adele), z) = V.tube X (g, z) := by
  rw [tube_lower]; simp [tube, Prod.mk_zero_zero]

@[simp] theorem tube_one : V.tube (.one 𝓛) = fun _ => ⊥ := by funext; simp [tube]

@[simp] theorem tube_copy (σ h) : V.tube (X.copy σ h) = fun z => perm σ (V.tube X z) := by funext; simp [tube]

@[simp] theorem tube_mul (d) : V.tube (X.mul Y d) = fun z => V.tube X z ⊔ V.tube Y z := by funext; simp [tube]

theorem sample_tube_copy (σ h) (N : K.Sub Unit) : sampledSystem₂ (perm σ N) (V.tube (X.copy σ h)) = sampledSystem₂ N (V.tube X) :=
  (sample_eq_iff.2 ⟨σ, rfl, by simp⟩).symm

theorem sample_tube_disjointCopy {S : Set Site} (c : S.Countable) : sampledSystem₂ ⊤ (V.tube (X.fresh c)) = sampledSystem₂ ⊤ (V.tube X) := by
  simpa [-tube_copy] using! V.sample_tube_copy X _ (X.exists_fresh c).choose_spec.1 ⊤

theorem sample_tube_mul (d) : sampledSystem₂ ⊤ (V.tube (X.mul Y d)) = sampledSystem₂ ⊤ (V.tube X) * sampledSystem₂ ⊤ (V.tube Y) := by
  rw [sampled_mul_of_disjoint d (Class.top _) (V.on_tube X) (Class.top _) (V.on_tube Y)]; simp

theorem sampledSystem_tube_times : sampledSystem₂ ⊤ (V.tube (X.times Y)) = sampledSystem₂ ⊤ (V.tube X) * sampledSystem₂ ⊤ (V.tube Y) := by rw [sample_tube_mul, sample_tube_disjointCopy]

theorem sampledSystem_tube_pow : ∀ k, sampledSystem₂ ⊤ (V.tube (X.pow k)) = sampledSystem₂ ⊤ (V.tube X) ^ k
  | 0 => by simp [Marked.pow, Samp.one_def]
  | k + 1 => by rw [Marked.pow, sampledSystem_tube_times, sampledSystem_tube_pow k, pow_succ']

end Place
end RankTwoForms.Leaf
