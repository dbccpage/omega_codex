import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Ext
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {ι κ : Type} [Finite ι] [Finite κ] {S : Surface K G P} {S' : Surface K' G P'} (e : S.Ext S') (v : S'.Var)

def HasValue (B : P → K.Sub κ) (A : K'.Sub κ) : Prop :=
  Tracks S.generic (fun _ => .refl v.const) (fun x => v.kernels (e.pt x)) (v.kernels v.pt) (fun x => e.emb (B x)) A

@[irreducible] def value (B : P → K.Sub κ) : K'.Sub κ := Classical.epsilon (e.HasValue v B)

variable {e v} {B B' : P → K.Sub κ} {A A' : K'.Sub κ} {ε : ℝ}

theorem Under.hasValue (u : e.Under v) (X : K.Sub κ) : e.HasValue v (fun _ => X) (e.emb X) := Tracks.const (u.const ⟨X, trivial, rfl⟩)

theorem Under.hasValue_K (u : e.Under v) {T} (m : T ∈ S.frames) (ψ) : e.HasValue v (T.K · ψ) ((e.frame T).K v.pt ψ) := by
  simp only [HasValue, ← e.K_eq m]
  exact Tracks.gen (B := fun x => v.kernels (e.pt x)) (A := v.kernels v.pt) (⟨_, u.frames m⟩, ψ)

theorem tracks_of_values {Y} (h : v.Values A Y) :
    Tracks S.generic (fun _ => .refl v.const) (fun x => v.kernels (e.pt x)) (v.kernels v.pt) (fun x => Y (e.pt x)) A := fun ε p =>
  (h ε p).imp fun _ h => ⟨h.1, e.tendsto_generic.eventually h.2⟩

variable (e v) in
theorem tendsToType [IsRich K'] : TendsToType S.generic (fun _ => .refl v.const) (fun x => v.kernels (e.pt x)) (v.kernels v.pt) := by
  intro α _ p g X c
  simpa only [Function.comp_def] using (v.tendsToType p g X c).comp e.tendsto_generic

namespace HasValue
variable (h : e.HasValue v B A) (h' : e.HasValue v B' A')

protected theorem pi {B : ι → P → K.Sub κ} {A : ι → K'.Sub κ} (h : ∀ i, e.HasValue v (B i) (A i)) :
    e.HasValue v (fun x => pi (B · x)) (pi A) := by
  simpa [HasValue] using Generation.tracks_pi (Y := fun x i => e.emb (B i x)) h

include h

protected theorem map (f : Mat κ ι) : e.HasValue v (fun x => (B x).map f) (A.map f) := by simpa [HasValue] using Tracks.map h f
protected theorem comap (f : Mat ι κ) : e.HasValue v (fun x => (B x).comap f) (A.comap f) := by simpa [HasValue] using Tracks.comap h f
theorem copy (g) : e.HasValue v (fun x => perm g (B x)) (perm g A) := by simpa [HasValue] using Tracks.copy h g

include h' in
protected theorem inf : e.HasValue v (fun x => B x ⊓ B' x) (A ⊓ A') := by simpa [HasValue] using Tracks.inf h h'

include h' in
protected theorem sup : e.HasValue v (fun x => B x ⊔ B' x) (A ⊔ A') := by simpa [HasValue] using Tracks.sup h h'

variable [IsRich K']

theorem field : v.field A := (v.field.closed κ).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
  let ⟨e, d, _⟩ := h ε p
  ⟨_, Class.relImage _ (v.const_le e.const) (Class.sigma _ fun i => v.field.perm_mem _ (v.field_K (e.g i).2.1.2 _)), d⟩

theorem tendsto_rk : Tendsto (fun x => rk (B x)) S.generic (𝓝 (rk A)) := by
  simpa using (e.tendsToType v).tendsto_rk h

section
include h'

theorem tendsto_excess₂ : Tendsto (fun x => exc (B x) (B' x)) S.generic (𝓝 (exc A A')) := by
  simpa only [exc] using (h.sup h').tendsto_rk.sub h'.tendsto_rk

theorem tendsto_dist : Tendsto (fun x => dist (B x) (B' x)) S.generic (𝓝 (dist A A')) := (h.tendsto_excess₂ h').add (h'.tendsto_excess₂ h)

theorem dist_le (l : ∀ᶠ x in S.generic, dist (B x) (B' x) ≤ ε) : dist A A' ≤ ε := le_of_tendsto (h.tendsto_dist h') l

end

theorem unique (h' : e.HasValue v B A') : A = A' := dist_le_zero.1 (h.dist_le h' (by simp))

theorem value_eq : e.value v B = A := by rw [value]; exact unique (Classical.epsilon_spec ⟨A, h⟩) h

protected theorem «on» {Z : Set Site} (c : Z.Countable) (o : ∀ x, On Z (B x)) : On Z A :=
  ⟨Z, le_rfl, c, fun g f => (h.copy g).unique (by simpa only [On.fixed (o _) f] using h)⟩

theorem act (g : G) : e.HasValue v (fun x => B (g • x)) (v.act g A) := by
  obtain ⟨Y, y, -⟩ := v.exists_values h.field (R := .univ) (by simp)
  have t := ((e.tendsToType v).tendsto_dist h (tracks_of_values y)).comp (S.tendsto_smul_generic g)
  exact Tracks.of_near fun ε p => ⟨_, _, tracks_of_values (v.values_act y g), by simpa, by simpa using t.eventually_lt_const (u := ε) (by simpa)⟩

end HasValue

theorem hasValue_of_near [IsRich K'] (h : ∀ ε > 0, ∃ B' A', e.HasValue v B' A' ∧ ∀ᶠ x in S.generic, dist (B' x) (B x) ≤ ε) :
    e.HasValue v B (e.value v B) := by
  choose B' A' k l using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨A, t⟩ : ∃ A, Tendsto A' atTop (𝓝 A) := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_tendsto_0' _ (fun n m i => (k n).dist_le (k m) <| by
      filter_upwards [l n, l m] with x a b
      exact (dist_triangle_right ..).trans (add_le_add a (b.trans (Nat.one_div_le_one_div i)))) (add_zero (0 : ℝ) ▸ z.add z)
  have : e.HasValue v B A := Tracks.of_near fun ε p => by
    obtain ⟨n, a, b⟩ := ((Metric.tendsto_nhds.1 t ε p).and (z.eventually_lt_const p)).exists
    exact ⟨_, _, k n, by rwa [dist_comm], (l n).mono fun x d => by simpa [dist_comm] using d.trans_lt b⟩
  rwa [this.value_eq]

end SteinbergRankThree.Surface.Ext
