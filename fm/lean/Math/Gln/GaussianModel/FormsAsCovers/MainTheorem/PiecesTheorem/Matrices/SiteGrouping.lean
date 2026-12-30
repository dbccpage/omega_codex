import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.CellPacking

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology

variable {K F X : Type} [OpField K] [OpField F] {T : Set Site}

def pair : Site × Site ≃ Site := (Cardinal.eq.1 (by rw [← Cardinal.mul_def, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)])).some

def bunch (t : Site) : Site := (pair.symm t).1

def lift : 𝔖 →* 𝔖 := .mk' (fun g => pair.permCongr (g.prodCongr (.refl _))) fun _ _ => by ext1 t; obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective t; simp

@[simp] theorem lift_pair (g a b) : lift g (pair (a, b)) = pair (g a, b) := by simp [lift]
@[simp] theorem bunch_pair (a b) : bunch (pair (a, b)) = a := by simp [bunch]

theorem lift_fix {g : 𝔖} {t} : g (bunch t) = bunch t → lift g t = t := by obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective t; simp

def head : Site ↪ Site := ⟨fun t => pair (t, Classical.arbitrary _), fun _ _ => by simp⟩

def within (a : Site) : Site ↪ Site := ⟨fun t => pair (a, t), fun _ _ => by simp⟩

def Bunch (X : Type) : Type := X

namespace Bunch

theorem lies_of [MulAction 𝔖 X] [Nominal X] {x : X} (c : T.Countable) (h : ∀ g : 𝔖, (∀ t ∈ T, g t = t) → lift g • x = x) : Lies (bunch ⁻¹' T) x := by
  obtain ⟨U, count, o⟩ := exists_lies x
  obtain ⟨J, d⟩ := exists_avoid (c.union (count.image bunch))
  classical
  obtain ⟨g, e⟩ := Site.exists_extend (f := fun t => if t ∈ T then t else J t) (c.union (count.image bunch)) fun a _ b _ e => by
    dsimp only at e; split_ifs at e with i j j
    exacts [e, (d.ne_of_mem ⟨b, rfl⟩ (.inl i) e.symm).elim, (d.ne_of_mem ⟨a, rfl⟩ (.inl j) e).elim, J.injective e]
  refine (o.inter (h g (fun t m => by simp [e t (.inl m), m]) ▸ o.image (lift g))).mono ?_
  rintro _ ⟨m, t, k, rfl⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := pair.surjective t
  specialize e a (.inr ⟨_, k, bunch_pair ..⟩)
  split_ifs at e with i
  exacts [by simpa [e], (d.ne_of_mem ⟨a, rfl⟩ (.inr ⟨_, m, rfl⟩) (by simp [e])).elim]

theorem exists_swap (φ : K →ₒ F) (h : ∀ (g : 𝔖) (T : Set Site) (x : ℕ → F), T.Countable → (∀ s ∈ T, g s = s) → ∃ θ, IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, φ θ * x n = g • x n * φ θ)
    {g : 𝔖} (x : ℕ → F) (c : T.Countable) (fix : ∀ s ∈ T, g s = s) : ∃ θ, IsUnit θ ∧ (∃ V ⊆ Tᶜ, V.Countable ∧ ∀ g : 𝔖, (∀ s ∈ V, g s = s) → lift g • θ = θ) ∧
      ∀ n, φ θ * x n = lift g • x n * φ θ := by
  obtain ⟨⟨U, count, o⟩, J, d⟩ := And.intro (exists_lies (x, lift g • x)) (exists_avoid c)
  obtain ⟨θ, u, l, e⟩ := h (lift g) (U ∩ bunch ⁻¹' T) x (count.mono Set.inter_subset_left) fun _ m => lift_fix (fix _ m.2)
  obtain ⟨k, same, l⟩ := Free.exists_into count l (within (J (Classical.arbitrary _)))
  obtain ⟨V, sub, few, l⟩ := l.exists_countable
  refine ⟨k • θ, u.map (MulSemiringAction.toRingHom 𝔖 K k), ⟨_, Set.image_subset_iff.2 (sub.trans (Set.union_subset (fun _ m n => m.2 ⟨m.1, n⟩)
    (Set.range_subset_iff.2 fun _ => d.notMem_of_mem_left ⟨_, (bunch_pair ..).symm⟩))), few.image bunch, fun _ h => l.fixed fun t m => lift_fix (h _ ⟨t, m, rfl⟩)⟩, fun n => ?_⟩
  replace e := congrArg (k • ·) (e n)
  simp only [smul_mul', ← map_smul φ] at e
  rwa [show k • x n = _ from congrArg (·.1 n) (o.fixed same), show k • lift g • x n = _ from congrArg (·.2 n) (o.fixed same)] at e

instance : OpField (Bunch K) where
  toNorm := inferInstanceAs (Norm K)
  toRing := (inferInstance : Ring K)
  toMetricSpace := (inferInstance : MetricSpace K)
  toMulSemiringAction := .compHom K lift
  dist_eq := OpField.dist_eq (R := K)
  norm_one := OpField.norm_one (R := K)
  rank_mul_le_left := OpField.rank_mul_le_left (R := K)
  rank_mul_le_right := OpField.rank_mul_le_right (R := K)
  rank_add := OpField.rank_add (R := K)
  regular := OpField.regular (R := K)
  complete := OpField.complete (R := K)
  lies x := let ⟨U, c, o⟩ := exists_lies (α := K) x; ⟨_, Set.subset_univ _, c.image bunch, fun _ h => o.fixed fun t m => lift_fix (h _ ⟨t, m, rfl⟩)⟩
  tensor := fun ⟨_, ⟨_, a, b, c⟩, _, d, e, f⟩ => OpField.tensor (R := K) ((lies_of (X := K) b c).apart (lies_of (X := K) e f) ((disjoint_compl_right.mono a d).preimage _))
  exists_fraction := OpField.exists_fraction (R := K)
  swaps _ _ := exists_swap (.id K) OpField.swaps

def of : K ≃+* Bunch K := .refl K

@[simp] theorem norm_of (x : K) : ‖of x‖ = ‖x‖ := rfl
theorem smul_of (g : 𝔖) (x : K) : g • of x = of (lift g • x) := rfl

theorem rank_move (J) (x : K) : ‖move J x‖ = ‖x‖ := let ⟨_, e⟩ := exists_move_eq J x; e ▸ rank_smul ..

def incl : K →ₒ Bunch K := ⟨of.toRingHom.comp (moveHom head), fun g x => move_smul head (h := lift g) (fun _ => (lift_pair ..).symm) x, rank_move head⟩

def map (φ : K →ₒ F) : Bunch K →ₒ Bunch F := ⟨φ.toRingHom, fun g => φ.map_smul' (lift g), φ.rank_map⟩

variable [Consts K F]

instance : Consts (Bunch K) (Bunch F) := ⟨map (emb K F)⟩

instance [Serves K F] : Serves (Bunch K) (Bunch F) := ⟨fun _ _ => exists_swap (emb K F) (Serves.out (K := K))⟩

theorem exists_conj [Serves K F] (J) (x : ℕ → F) : ∃ θ : Kˣ, ∀ n, emb K F θ * move head (x n) * emb K F θ⁻¹.1 = move J (x n) := by
  obtain ⟨⟨g, a⟩, h, b⟩ := And.intro (exists_move_eq head x) (exists_move_eq J x)
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := K) (h * g⁻¹) ∅ (g • x) Set.countable_empty nofun
  refine ⟨θ, fun n => ?_⟩
  rw [← map_move head (· n) (fun _ _ => rfl) x, ← map_move J (· n) (fun _ _ => rfl) x, a, b, show emb K F θ * _ = _ * emb K F θ from e n, mul_assoc, ← map_mul]; simp [mul_smul]

def change : Change K F (Bunch K) (Bunch F) := ⟨incl, incl, fun a => (map_move head (emb K F) (emb K F).map_smul' a).symm, fun (a : K) s ε p => by
  obtain ⟨U, c, o⟩ := exists_lies_all s.countable_toSet
  obtain ⟨g, e⟩ := Site.exists_extend c head.injective.injOn
  refine ⟨g⁻¹ • a, le_add_of_le_of_nonneg (rank_smul g⁻¹ a).ge p.le, fun x m => le_add_of_le_of_nonneg (le_of_eq ?_) p.le⟩
  rw [← rank_smul g, smul_mul', ← map_smul, smul_inv_smul, ← move_eq _ (o x m) e]; rfl⟩

end FormsAsCovers.Summit.Prime.Yoneda.Bunch
