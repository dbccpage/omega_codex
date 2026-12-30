import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.SubspaceLattice
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Values
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs

namespace SteinbergRankThree.Descent.Copy

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {G : HaarGroup} {A : Base G} (F : A.Over) {Z : F.Ω.Sub Unit} {K : A.Ω.Sub Unit} {S P U : Set Site} {ε : ℝ}

def DenseFn (d : Spot F.k) (ε : ℝ) (Z : F.Ω.Sub Unit) : Prop :=
  ∃ W, A.v.field W ∧
    d.density * rk W + rk Z * rk d.Q - 2 * rk (Z ⊓ F.const d.Q ⊓ (F.const d.map.graph).relPreimage (F.incl.fn.emb W)) ≤ ε * rk d.Q

variable {F}

theorem exists_spot (d : Spread F.consts S ∅ ε) (q : F.v.const d.Q) (g : F.v.const d.map.graph) (t : d.Dense F.consts ⊤)
    (z : d.Dense F.fns Z) (o : On S Z) : ∃ d : Spot F.k, d.Sparse F.base.range S ε ∧ DenseFn F d ε Z := by
  obtain ⟨Q, -, q⟩ := F.const_eq.le q
  obtain ⟨f, g⟩ : ∃ f : F.k.Map Unit Unit, F.const f.graph = d.map.graph := by
    obtain ⟨Γ, -, e⟩ := F.const_eq.le g
    exact ⟨F.const.invOn.toPHom.onMap d.map, by rw [PHom.graph_onMap _ (F.const_eq.le g), ← e]; exact congrArg _ F.const.invOn_apply⟩
  obtain ⟨_, ⟨R, -, rfl⟩, t⟩ := t
  obtain ⟨_, ⟨W, w, rfl⟩, z⟩ := z
  replace q : F.const Q = d.Q := q
  have r : rk d.Q = rk Q := by simp [← q]
  have off : On Sᶜ d.Q := by simpa using d.on_Q
  have key (X : A.k.Sub Unit) : rk (d.Q ⊓ d.map.preimage (F.const (F.base X))) = rk (Q ⊓ f.preimage (F.base X)) := by
    rw [← F.const.rk_eq (Q ⊓ _)]; simp only [Lin.Map.preimage, ← g, ← q]; congr 1; simp
  refine ⟨⟨Q, F.base R, f, d.density⟩, ⟨fun (h : Q = ⊥) => d.ne_bot (by simp [← q, h]), d.pos, by simpa [← q] using off, F.base.range_self R, ?_, ?_⟩,
    W, w, ?_⟩
  · rintro _ ⟨X, -, rfl⟩
    have := d.sparse (Z := F.const (F.base X)) ⟨X, trivial, rfl⟩
    simpa [key, r] using this
  · simp [Spot.gap, excess_eq_rank_sub_rank_inf₂, key, r] at t ⊢; linarith
  · rw [excess_eq_rank_sub_rank_inf₂, Indep.rk_inf (R := Z) (Q := d.Q) (by sites), r] at z
    dsimp only
    rw [q, g, ← F.incl.fn.emb.rk_eq w]
    change 2 * (_ - rk (_ ⊓ d.map.graph.relPreimage (F.incl.fn.emb W))) + _ * rk (F.incl.fn.emb W) ≤ _ at z
    linarith

theorem DenseFn.exists_value {d : Spot F.k} (h : DenseFn F d ε Z) (s : d.Sparse F.base.range S ε) (u : d.IsSupportedOn₃ Pᶜ) (e : 0 < ε) (z : F.v.field Z)
    (o : On S Z) (k : A.v.field K) (p : On P K) (C : Fin 3 → F.k.Sub Unit) : ∃ V, On (S ∪ P) V ∧ d.Dense F.base.range (4 * ε) V ∧
      ∀ i, dist (exc (C i) V) (exc (F.const (C i)) (Z ⊔ F.incl.fn.emb K)) < ε := by
  obtain ⟨W, w, h⟩ := h
  let E := A.extend F.base
  let g : F.Hom E := ⟨.id _, rfl⟩
  let f := g.comp F.incl
  obtain ⟨Z', vz, hz⟩ := g.exists_values z o
  obtain ⟨W', vw, hw⟩ := f.exists_values w (GaussianFoundations.exists_on W).choose_spec.2
  obtain ⟨K', vk, hk⟩ := f.exists_values k p
  rw [F.incl.fn_comp g w] at vw
  rw [F.incl.fn_comp g k] at vk
  have c {ι : Type} [Finite ι] (X : F.k.Sub ι) : E.v.const (E.const X) := E.const_eq.ge (E.const.range_self X)
  have c' {ι : Type} [Finite ι] (X : F.k.Sub ι) : F.v.field (F.const X) := F.v.const_le (F.const_eq.ge (F.const.range_self X))
  have gc {ι : Type} [Finite ι] (X : F.k.Sub ι) : g.fn.emb (F.const X) = E.const X := g.fn_const X
  have w' := F.incl.fn.field w
  have k' := F.incl.fn.field k
  have a := (((E.v.tendsto_rk vw).const_mul d.density).add ((E.v.tendsto_rk vz).mul_const (rk d.Q))).sub <|
    (E.v.tendsto_rk ((vz.inf (E.v.values_const (c d.Q))).inf (E.v.values_relImage (Class.relSymm _ (c d.map.graph)) vw))).const_mul 2
  simp only [relImage_relSymm] at a
  replace a := a.eventually_lt_const (u := 2 * ε * rk d.Q) (by
    have m := F.v.field.inf z (c' d.Q)
    have n := F.v.field.relPreimage (c' d.map.graph) w'
    rw [← gc, ← gc, ← g.fn.emb.map_relPreimage (c' _) w', ← g.fn.emb.map_inf z (c' _), ← g.fn.emb.map_inf m n, g.fn.emb.rk_eq w',
      g.fn.emb.rk_eq (F.v.field.inf m n), F.incl.fn.emb.rk_eq w, g.fn.emb.rk_eq z]
    linarith [mul_pos e ((rk_nonneg d.Q).lt_of_ne' (by simpa using s.ne_bot))])
  have b := eventually_all.2 fun i => Metric.tendsto_nhds.1 (E.v.tendsto_excess₂ (E.v.values_const (c (C i))) (vz.sup vk)) ε e
  obtain ⟨y, r, a, b⟩ := ((Surface.Ground.Pointed.out (F := f.var.toGround)).and_eventually (a.and b)).exists
  obtain ⟨Z₀, -, ez : E.const Z₀ = _⟩ := (hz y).2 fun T m ψ => have ⟨X, _, x⟩ := r T m ψ; ⟨F.base X, trivial, x⟩
  obtain ⟨W₀, -, ew : E.const (F.base W₀) = _⟩ := (hw y).2 r
  obtain ⟨K₀, -, ek : E.const (F.base K₀) = _⟩ := (hk y).2 r
  have oz : On S Z₀ := E.const.on_iff.1 (ez ▸ (hz y).1)
  have ok : On P (F.base K₀) := E.const.on_iff.1 (ek ▸ (hk y).1)
  refine ⟨Z₀ ⊔ F.base K₀, by sites, (s.sup_inf (δ := 2 * ε) u (On.inl oz) (On.inr ok) ⟨_, F.base.range_self W₀, a.le.trans' ?_⟩
    (s.rational e.le u (F.base.range_self K₀) (by rwa [compl_compl]))).1.mono (by linarith), fun i => (b i).trans_eq' ?_⟩
  · rw [← ez, ← ew, ← E.const.map_relPreimage, ← E.const.map_inf, ← E.const.map_inf, E.const.rk_eq, E.const.rk_eq, E.const.rk_eq]; rfl
  · rw [← ez, ← ek, ← E.const.map_sup, E.const.excess_hom_eq, ← gc, ← g.fn.emb.map_sup z k', g.fn.emb.exc_apply_apply (c' _) (F.v.field.sup z k')]

end SteinbergRankThree.Descent.Copy
