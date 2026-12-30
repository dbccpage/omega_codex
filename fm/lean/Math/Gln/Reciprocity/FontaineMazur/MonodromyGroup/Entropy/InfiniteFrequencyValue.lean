import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ Λ' : DepthSpace}

structure Value (G : Ground Λ) (H : Ground Λ') where
  filter : Ultrafilter ℝ
  le_atTop : (filter : Filter ℝ) ≤ atTop
  toFun : (ℝ → G.Sub) → H.Sub
  map_bot : toFun (fun _ => ⊥) = ⊥
  map_top : toFun (fun _ => ⊤) = ⊤
  map_sup : ∀ A B : ℝ → G.Sub, toFun (fun u => A u ⊔ B u) = toFun A ⊔ toFun B
  map_inf : ∀ A B : ℝ → G.Sub, toFun (fun u => A u ⊓ B u) = toFun A ⊓ toFun B
  map_rename : ∀ f (A : ℝ → G.Sub), toFun (fun u => (G.rename f).sub (A u)) = (H.rename f).sub (toFun A)
  tendsto_val : ∀ A, Tendsto (fun u => val (A u)) filter (𝓝 (val (toFun A)))

theorem exists_value (G : Ground Λ) : ∃ (Λ' : DepthSpace) (H : Ground Λ'), Nonempty (Value G H) := by
  let l : Filter (ℝ × ℕ) := atTop.curry atTop
  have : l.NeBot := by
    rw [← frequently_true_iff_neBot, frequently_curry_iff]
    exact .of_forall fun _ => .of_forall fun _ => trivial
  let c : Scales (ℝ × ℕ) := .ofFilter l (fun i => i.2 + 1) (fun _ => by positivity)
    ⟨Prod.snd, tendsto_snd.mono_left curry_le_prod⟩
  have le : (c.filter : Filter (ℝ × ℕ)) ≤ l := Scales.ofFilter_le ..
  obtain ⟨Λ', D, H, ⟨L⟩⟩ := c.exists_limit fun _ => G
  have has (A : ℝ → G.Sub) : L.HasLim fun i => A i.1 := by
    refine .of_approx_degGE fun ε pos => ⟨-1, le (eventually_curry_iff.2 (.of_forall fun u => ?_))⟩
    obtain ⟨T, fin, near⟩ := G.dense_finDeg.exists_dist_lt (A u) pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-T.deg)] with n hn
    exact ⟨T, ⟨fin, by change -1 * ((n : ℝ) + 1) ≤ _; linarith⟩, near.le⟩
  choose v hv using has
  exact ⟨Λ', H, ⟨c.filter.map Prod.fst, tendsto_fst.mono_left (le.trans curry_le_prod), v,
    (hv _).unique L.bot, (hv _).unique L.top, fun A B => (hv _).unique (L.sup (hv A) (hv B)),
    fun A B => (hv _).unique (L.inf (hv A) (hv B)), fun f A => (hv _).unique ((L.rename f).sub (hv A)),
    fun A => L.tendsto_val (hv A)⟩⟩

namespace Value

variable {G : Ground Λ} {H : Ground Λ'} (v : Value G H) (A B : ℝ → G.Sub) {a : ℝ}

instance : CoeFun (Value G H) fun _ => (ℝ → G.Sub) → H.Sub := ⟨toFun⟩

attribute [coe] toFun
attribute [simp] map_bot map_top map_sup map_inf map_rename

@[simp] theorem map_left : v (fun u => G.tensor.left (A u)) = H.tensor.left (v A) := by
  simp only [Ground.left_eq, map_rename]

@[simp] theorem map_right : v (fun u => G.tensor.right (A u)) = H.tensor.right (v A) := by
  simp only [Ground.right_eq, map_rename]

theorem tendsto_relVal : Tendsto (fun u => relVal (A u) (B u)) v.filter (𝓝 (relVal (v A) (v B))) := by
  simpa only [relVal, v.map_inf] using (v.tendsto_val A).sub (v.tendsto_val fun u => A u ⊓ B u)

theorem tendsto_dist : Tendsto (fun u => dist (A u) (B u)) v.filter (𝓝 (dist (v A) (v B))) := by
  simpa only [dist_eq_relVal_add_relVal] using (v.tendsto_relVal A B).add (v.tendsto_relVal B A)

variable {A B}

theorem val_le (h : ∀ᶠ u in atTop, val (A u) ≤ a) : val (v A) ≤ a := le_of_tendsto (v.tendsto_val A) (v.le_atTop h)

theorem le_val (h : ∀ᶠ u in atTop, a ≤ val (A u)) : a ≤ val (v A) := ge_of_tendsto (v.tendsto_val A) (v.le_atTop h)

theorem relVal_le (h : ∀ᶠ u in atTop, relVal (A u) (B u) ≤ a) : relVal (v A) (v B) ≤ a :=
  le_of_tendsto (v.tendsto_relVal A B) (v.le_atTop h)

theorem dist_le (h : ∀ᶠ u in atTop, dist (A u) (B u) ≤ a) : dist (v A) (v B) ≤ a :=
  le_of_tendsto (v.tendsto_dist A B) (v.le_atTop h)

theorem mono (h : ∀ᶠ u in atTop, A u ≤ B u) : v A ≤ v B :=
  relVal_nonpos_iff.1 (v.relVal_le (h.mono fun _ => relVal_nonpos_iff.2))

end Value

end FontaineMazurTheory.Monodromy
