import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space Sheaves
variable {P ι Λ Λ' : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ'] {k k' : ℕ} {Y : Space P} {B : P → ℝ}

section
variable {l : Filter ι} {V : Submodule ℝ (P → ℝ)} {S : ι → Sheaves P} {T : Sheaves P}

variable (V S T) in
structure Alike : Prop where
  const (i) : (S i).C = T.C
  left (i) : V ≤ (S i).Div
  right : V ≤ T.Div

variable (l V) in
def Converges (χ : ∀ i, (S i).Ob → ℝ) (M : ∀ i, (S i).Ob) (χ' : T.Ob → ℝ) (N : T.Ob) : Prop :=
  ∀ u ∈ V, Tendsto (fun i => χ i ((S i).twist u (M i))) l (𝓝 (χ' (T.twist u N)))

variable (l V S T) in
def matched : Subalgebra ℝ ((∀ i, (S i).Ring) × T.Ring) where
  carrier := {x | ∀ ⦃χ M χ' N⦄, Converges l V χ M χ' N → Converges l V (fun i => (S i).act (x.1 i) (χ i)) M (T.act x.2 χ') N}
  mul_mem' a b _ _ _ _ h := by simpa using a (b h)
  add_mem' a b _ _ _ _ h u m := by simpa using (a h u m).add (b h u m)
  algebraMap_mem' c _ _ _ _ h u m := by
    simpa only [Prod.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply] using (h u m).const_smul c

theorem Alike.op (a : Alike V S T) {ζ : Poly P} (z : ζ ∈ MvPolynomial.supported ℝ V) {χ M χ' N} (h : Converges l V χ M χ' N) :
    Tendsto (fun i => (S i).op ζ (χ i) (M i)) l (𝓝 (T.op ζ χ' N)) := by
  suffices _ ≤ (matched l V S T).comap ((AlgHom.pi fun i => MvPolynomial.aeval (S i).log).prod (MvPolynomial.aeval T.log)) by
    simpa [twist_zero, op_apply] using this z h 0 V.zero_mem
  refine Algebra.adjoin_le (Set.image_subset_iff.2 fun v m => ?_)
  replace m := V.neg_mem m
  have s : (fun i => (S i).shift (-v), T.shift (-v)) ∈ matched l V S T := fun χ M χ' N h u n => by
    simpa only [act_shift (a.left _ m), act_shift (a.right m), T.twist_add (a.right m) (a.right n), (S _).twist_add (a.left _ m) (a.left _ n)] using
      h _ (add_mem m n)
  replace s := sub_mem (one_mem _) s
  have := mul_mem s (Algebra.adjoin_le (Set.singleton_subset_iff.2 s) (Polynomial.aeval_mem_adjoin_singleton ℝ _ (p := (exists_logPoly (2 * T.C)).choose)))
  refine (Subalgebra.mem_comap ..).2 ?_
  convert this using 1
  refine Prod.ext (funext fun i => ?_) ?_ <;> simp [log, todd, a.const, Polynomial.aeval_prod_apply, Polynomial.aeval_pi_apply]

variable (π : Patch Y k Λ) {w : Weight Λ}

theorem Patch.form_mem (a : ∀ i, π.a i ∈ V ∧ π.b i ∈ V ∧ weigh π.label w (π.a i) ∈ V ∧ weigh π.label w (π.b i) ∈ V) (i j) :
    π.form w i j ∈ MvPolynomial.supported ℝ V := by
  have x {u} (h : u ∈ V) : .X u ∈ MvPolynomial.supported ℝ (V : Set (P → ℝ)) := MvPolynomial.X_mem_supported.2 h
  exact sub_mem (mul_mem (x (a i).2.2.1) (sum_mem fun _ _ => mul_mem (pow_mem (x (a i).1) _) (pow_mem (neg_mem (x (a j).2.1)) _)))
    (mul_mem (x (a j).2.2.2) (pow_mem (neg_mem (x (a j).2.1)) _))

variable (l V B) in
inductive Patch.HaveCommonFiltrationShape (n : ℕ) (χ : ∀ i, (S i).Ob → ℝ) (χ' : T.Ob → ℝ) : (∀ i, (S i).Ob) → T.Ob → Prop
  | of {M N} (x) : (∀ i, (S i).LiesOn (B ⊓ π.part B n x) (M i)) → T.LiesOn (B ⊓ π.part B n x) N → Converges l V χ M χ' N → HaveCommonFiltrationShape n χ χ' M N
  | ext {M₁ M M₂ N₁ N N₂} : HaveCommonFiltrationShape n χ χ' M₁ N₁ → HaveCommonFiltrationShape n χ χ' M₂ N₂ → (∀ i, (S i).Ext (M₁ i) (M i) (M₂ i)) → T.Ext N₁ N N₂ → HaveCommonFiltrationShape n χ χ' M N

theorem Patch.HaveCommonFiltrationShape.tendsto {n χ χ' M N} (h : π.HaveCommonFiltrationShape B l V (S := S) (T := T) n χ χ' M N) (a : Alike V S T)
    (z : ∀ i j, π.form w i j ∈ MvPolynomial.supported ℝ V) {t : ∀ i, (S i).Ob → ℝ} {t'} (f : ∀ i, π.IsFar (S i) w B (χ i) (t i)) (f' : π.IsFar T w B χ' t')
    (m : ∀ i M, (S i).LiesOn (B ⊓ π.part B n none) M → t i M = 0) (m' : ∀ N, T.LiesOn (B ⊓ π.part B n none) N → t' N = 0) :
    Tendsto (fun i => t i (M i)) l (𝓝 (t' N)) := by
  suffices (∀ i, (S i).LiesOn B (M i)) ∧ T.LiesOn B N ∧ Tendsto (fun i => t i (M i)) l (𝓝 (t' N)) from this.2.2
  induction h with
  | of x p q c =>
    have b i := (p i).mono (D' := B) (by simp)
    have b' := q.mono (D' := B) (by simp)
    refine ⟨b, b', ?_⟩
    obtain _ | x := x
    · simpa only [m _ _ (p _), m' _ q] using tendsto_const_nhds
    · rw [f'.cycle b' (q.mono (D' := π.piece x.1 x.2) fun _ _ => inf_le_right)]
      exact (a.op (z _ _) c).congr fun i => ((f i).cycle (b i) ((p i).mono fun _ _ => inf_le_right)).symm
  | ext _ _ e e' x y =>
    have b i := (thick_liesOn B).ext₂ (e i) (x.1 i) (y.1 i)
    have b' := (thick_liesOn B).ext₂ e' x.2.1 y.2.1
    exact ⟨b, b', f'.1 e' x.2.1 b' y.2.1 ▸ (x.2.2.add y.2.2).congr fun i => ((f i).1 (e i) (x.1 i) (b i) (y.1 i)).symm⟩

end

structure IsFunctor (V : Submodule ℝ (P → ℝ)) {S T : Sheaves P} (F : S.Ob → T.Ob) : Prop where
  alike : Alike V (fun _ : Unit => S) T
  ext {A B C} : S.Ext A B C → T.Ext (F A) (F B) (F C)
  twist {u} : u ∈ V → ∀ M, F (S.twist u M) = T.twist u (F M)
  liesOn {D M} : S.LiesOn D M → T.LiesOn D (F M)

namespace Patch
variable {π : Patch Y k Λ}

theorem IsFar.comp {V} {S T : Sheaves P} {F : S.Ob → T.Ob} {w χ t} (h : π.IsFar T w B χ t) (f : IsFunctor V F)
    (z : ∀ i j, π.form w i j ∈ MvPolynomial.supported ℝ V) : π.IsFar S w B (χ ∘ F) (t ∘ F) where
  additive _ _ _ e a b c := h.1 (f.ext e) (f.liesOn a) (f.liesOn b) (f.liesOn c)
  cycle {i j M} a b := (h.cycle (f.liesOn a) (f.liesOn b)).trans <| .symm <| tendsto_const_nhds_iff.1 <|
    f.alike.op (l := ⊤) (χ := fun _ => χ ∘ F) (M := fun _ => M) (z i j) fun u m => by simp [f.twist m]
  main := h.main.imp fun _ z _ a => z _ (f.liesOn a)

variable (π) in
theorem comm (π' : Patch Y k' Λ') (d : B ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ w w' χ t t' s s', π.IsFar T w B χ t → π'.IsFar T w' B χ t' →
    π.IsFar T w B t' s → π'.IsFar T w' B t s' → ∀ M, T.LiesOn B M → s M = s' M := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => eventually_cover (fun x : _ × _ => π.part B n x.1 ⊓ π'.part B n x.2) d
    (fun _ => inf_div (π.part_div d n _) (π'.part_div d n _)) (2 * n + 2) fun p q => let ⟨x, a⟩ := π.exists_part B n p q; let ⟨y, b⟩ := π'.exists_part B n p q
      ⟨(x, y), by dsimp; grind⟩] with T cov w w' χ t t' s s' f f' g g' M m
  obtain ⟨n, ⟨a, a'⟩, b, b'⟩ := ((f.eventually_main.and f'.eventually_main).and (g.eventually_main.and g'.eventually_main)).exists
  refine sub_eq_zero.1 (cov n _ (g.1.sub g'.1) (fun ⟨x, y⟩ N l => ?_) M m)
  have on {N} (l : T.LiesOn (B ⊓ (π.part B n x ⊓ π'.part B n y)) N) : T.LiesOn B N ∧ T.LiesOn (π.part B n x) N ∧ T.LiesOn (π'.part B n y) N :=
    ⟨l.mono (by simp), l.mono (by simp), l.mono (by simp)⟩
  have c {χ χ'} e ζ := (thick_liesOn _).op_congr (χ := χ) (χ' := χ') e ζ l
  replace l := on l
  obtain ⟨l, p, q⟩ := l
  rcases x with _ | x <;> rcases y with _ | y
  · simp [b N p, b' N q]
  · simp [b N p, g'.cycle l q, c (χ' := 0) fun N l => a N (on l).2.1]
  · simp [b' N q, g.cycle l p, c (χ' := 0) fun N l => a' N (on l).2.2]
  · simp [g.cycle l p, g'.cycle l q, c fun N l => f.cycle (on l).1 (on l).2.1, c fun N l => f'.cycle (on l).1 (on l).2.2, ← op_mul, mul_comm, -map_mul]

end Patch
end FormsAsCovers.Tests
