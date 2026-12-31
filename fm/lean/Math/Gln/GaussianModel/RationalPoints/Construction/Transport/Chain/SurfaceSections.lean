import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.FibreValues
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.ErrorSummation

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Topology Finset Lin.Sub LineBundle Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {ι β J : Type} [Finite ι] [Finite β]
  [Finite J] {Y Y' : (Fam (J → M k) L).Sub ι} {K : ℝ}

def Counted (t : J → ℤ) (Y Y' : (Fam (J → M k) L).Sub ι) (g : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ ⦃β : Type⦄ [Finite β] ⦃w : β → M k → k⦄ ⦃a : ℤ⦄, IsBasis w a → ∀ S : Finset (M k), rk (Γ t w Y' ⊓ Curve.cut w S fun u => shift t u Y) ≤
    rk (Γ t w Y) + ((rk Y' - rk Y) * max (a - #S + g) 0 + φ (a - #S + g))

theorem exc_sections_le_of_rk_le {σ : LineBundle (M k)} {w : β → M k → k} (m : ∀ b, w b ∈ σ.sec) (le : Y ≤ Y') {t S} {N : (Fam (J → M k) L).Sub (β × ι)}
    (hi : ∀ u, N ≤ (shift t u Y').scalarComap (evalAt ι w u)) (lo : ∀ u ∈ S, N ≤ (shift t u Y).scalarComap (evalAt ι w u))
    (h : ∀ {n} {w : Fin n → M k → k}, IsBasis w σ.deg → rk (Γ t w Y' ⊓ Curve.cut w S fun u => shift t u Y) ≤ rk (Γ t w Y) + K) : exc N (Γ t w Y) ≤ K := by
  obtain ⟨n, w', b, span⟩ := σ.isSystem.exists_basis
  obtain ⟨f, e⟩ := exists_matrix_evalAt ι (Fam (J → M k) L).M w w'
  replace e x := e x fun i g => span ▸ coeff_mem m i g
  have sub : N.scalarMap₂ f ≤ Γ t w' Y' ⊓ Curve.cut w' S fun u => shift t u Y := le_inf
    ((le_Γ_iff _ _ b.inSystem).2 fun u => scalarMap_le_iff_le_scalarComap.2 fun x n => by simpa [e] using hi u n) (Curve.le_cut.2 fun u o => scalarMap_le_iff_le_scalarComap.2 fun x n => by simpa [e] using lo u o n)
  have back : (Γ t w' Y).scalarComap f ≤ Γ t w Y := (le_Γ_iff _ _ ⟨_, _, σ.isSystem, m⟩).2 fun u x n => by
    simpa [e] using (le_Γ_iff t Y b.inSystem).1 le_rfl u (mem_scalarComap.1 n)
  grw [← back, ← excess_scalarMap_eq_excess_scalarComap, sub, excess_of_ge₂ (Γ_le_inf b.inSystem le ..), h b, add_sub_cancel_left]

variable (J) in
structure Net where
  (v v' : J → ℤ)
  (a b : ℕ)

namespace Net
variable (n : Net J) (Y)

variable (k) in
abbrev basis (a : ℕ) := secBasis (.single (0 : M k) a)

variable (k) in
abbrev Index : Type := Fin (Module.finrank k (Sec (.single (0 : M k) n.b))) × Fin (Module.finrank k (Sec (.single (0 : M k) n.a)))

variable (k) in
def funs (i : n.Index k) (s : M k × M k) : k := basis k n.a i.2 s.1 * basis k n.b i.1 s.2

def fibre (s : M k × M k) : (Fam (J → M k) L).Sub ι := shift n.v s.1 (shift n.v' s.2 Y)

def lies (s : M k × M k) : (Fam (J → M k) L).Sub (n.Index k × ι) := (n.fibre Y s).scalarComap (evalAt ι (n.funs k) s)

def curve (d : ℤ × ℤ) (c : M k × M k) : (Fam (J → M k) L).Sub (n.Index k × ι) :=
  Γ (d.1 • n.v + d.2 • n.v') (fun i s => n.funs k i (c.1 + d.1 • s, c.2 + d.2 • s)) (n.fibre Y c)

def all : (Fam (J → M k) L).Sub (n.Index k × ι) := (Γ n.v' (basis k n.b) (Γ n.v (basis k n.a) Y)).reindex (Equiv.prodAssoc ..).symm

variable {n Y} {N : (Fam (J → M k) L).Sub (n.Index k × ι)} {d : ℤ × ℤ} {c : M k × M k}

omit [Complete L] in
theorem shift_fibre (s) : shift (d.1 • n.v + d.2 • n.v') s (n.fibre Y c) = n.fibre Y (c.1 + d.1 • s, c.2 + d.2 • s) := by
  simp only [fibre, shift, Fam.pull_pull]
  refine (fun (φ ψ : (J → M k) → J → M k) s m s' m' (e : φ = ψ) => (by subst e; rfl : Fam.pull φ s m Y = Fam.pull ψ s' m' Y)) _ _ _ _ _ _ ?_
  ext; simp only [move, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; module

omit [Uncountable k] [Finite J] in
variable (n d c) in
theorem exists_bundle : ∃ σ : LineBundle (M k), σ.deg = d.1 ^ 2 * n.a + d.2 ^ 2 * n.b ∧ ∀ i, (fun s => n.funs k i (c.1 + d.1 • s, c.2 + d.2 • s)) ∈ σ.sec := by
  refine ⟨_, ?_, fun i => mul_mem (comp_mem (mem_std n.a i.2) fun s : M k => c.1 + d.1 • s) (comp_mem (mem_std n.b i.1) fun s : M k => c.2 + d.2 • s)⟩
  rw [deg_mul, LineBundle.deg_pull _ c.1 d.1 (by simp [Int.cast_smul_eq_zsmul]), LineBundle.deg_pull _ c.2 d.2 (by simp [Int.cast_smul_eq_zsmul])]
  simp [sq]

theorem le_on : N ≤ n.curve Y d c ↔ ∀ s, N ≤ n.lies Y (c.1 + d.1 • s, c.2 + d.2 • s) := by
  obtain ⟨σ, -, m⟩ := n.exists_bundle d c
  simp only [curve, le_Γ_iff _ _ ⟨_, _, σ.isSystem, m⟩, shift_fibre]; rfl

theorem on_mem {P : Class L} [P.HasScalars k] (closed : P.Closed) (y : P.fam _ Y) : P.fam _ (n.curve Y d c) :=
  let ⟨σ, _, m⟩ := n.exists_bundle d c; Γ_mem _ _ ⟨_, _, σ.isSystem, m⟩ closed (pull_mem (pull_mem y ..) ..)

theorem all_mem {P : Class L} [P.HasScalars k] (closed : P.Closed) (y : P.fam _ Y) : P.fam _ (n.all Y) :=
  Class.reindex _ (Γ_mem _ _ (inSystem_sec _) closed (Γ_mem _ _ (inSystem_sec _) closed y))

theorem le_row (u : M k) : N.reindex (Equiv.prodAssoc ..) ≤ (shift n.v' u (Γ n.v (basis k n.a) Y)).scalarComap (evalAt _ (basis k n.b) u) ↔
    ∀ s, N ≤ n.lies Y (s, u) := by
  have ev (x : _ → (Fam (J → M k) L).M) s : act (evalAt ι (basis k n.a) s) (act (evalAt _ (basis k n.b) u) x) =
      act (evalAt ι (n.funs k) (s, u)) fun i => x (Equiv.prodAssoc _ _ _ i) := by
    ext; simp only [act_evalAt, Fintype.sum_prod_type_right, smul_sum, smul_smul, funs]; rfl
  rw [shift_Γ _ _ (inSystem_sec _), ← scalarMap_le_iff_le_scalarComap, le_Γ_iff _ _ (inSystem_sec _)]
  simp only [scalarMap_le_iff_le_scalarComap]
  simp only [SetLike.le_def, mem_scalarComap, ev, mem_reindex, lies, fibre]
  exact forall_congr' fun s => ⟨fun h x m => @h (fun i => x ((i.1, i.2.1), i.2.2)) m, fun h _ m => h m⟩

theorem all_le (s) : n.all Y ≤ n.lies Y s := (le_row s.2).1 ((le_Γ_iff _ _ (inSystem_sec _)).1 (fun x m => by simpa [all] using m) _) s.1

theorem rk_all : rk (n.all Y) = count n.v' (Γ n.v (basis k n.a) Y) n.b := rk_reindex ..

theorem le_rk_all {S : ℕ → Finset (M k)} (mono : Monotone S) (large : ∀ m, #(S m) = m)
    (h : ∀ m, ∃ N, K ≤ rk N ∧ ∀ u ∈ S m, ∀ s, N ≤ n.lies Y (s, u)) : K ≤ rk (n.all Y) := by
  rw [rk_all]
  refine ge_of_tendsto' ((continuous_rk.tendsto _).comp (Fam.tendsto_cut _ _ (inSystem_sec _) mono (tendsto_id.congr fun m => (large m).symm))) fun m => ?_
  obtain ⟨N, l, h⟩ := h m
  exact (l.trans (rk_reindex ..).ge).trans (rk_mono (Curve.le_cut.2 fun u m => (le_row u).2 (h u m)))

theorem excess_curve_le₂ (le : Y ≤ Y') (hi : N ≤ n.all Y') {S : Finset (M k)} (lo : ∀ s ∈ S, N ≤ n.lies Y (c.1 + d.1 • s, c.2 + d.2 • s)) {t} (e : d.1 • n.v + d.2 • n.v' = t)
    (h : ∀ {m} {w : Fin m → M k → k}, IsBasis w (d.1 ^ 2 * n.a + d.2 ^ 2 * n.b) → rk (Γ t w Y' ⊓ Curve.cut w S fun u => shift t u Y) ≤ rk (Γ t w Y) + K) :
    exc N (n.curve Y d c) ≤ K := by
  obtain ⟨σ, deg, m⟩ := n.exists_bundle d c
  refine exc_sections_le_of_rk_le (Y := n.fibre Y c) (Y' := n.fibre Y' c) (S := S) m (Lax.mono _ (Lax.mono _ le)) (fun u => by rw [shift_fibre]; exact hi.trans (all_le _))
    (fun u o => by rw [shift_fibre]; exact lo u o) fun {_ w} b => ?_
  have sh (v s) (Y : (Fam (J → M k) L).Sub ι) : (Curve.cut w S fun u => shift t u (shift v s Y)) = shift v s (Curve.cut w S fun u => shift t u Y) := by
    rw [Curve.map_cut]; exact congrArg _ (funext fun u => (pull_shift Y _ _ (fun _ _ => funext fun _ => add_right_comm ..) u).symm)
  simpa only [e, fibre, sh, ← shift_Γ _ _ b.inSystem, ← Hom.map_inf, Emb.rk_eq] using h (deg ▸ b)

end Net
end GaussianFoundations.Points.Construction.Transport
