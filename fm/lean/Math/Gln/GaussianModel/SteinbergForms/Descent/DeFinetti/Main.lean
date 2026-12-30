import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.BoundedSlices
import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.FlatField

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Equiv Set Filter Topology
open GaussianFoundations.Nullstellensatz (FlatExt FlatTheory SitedUltraproduct)
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op)

variable {K F N : Lin} [Tensor K] [Tensor F] [Complete K] [IsRich K] {J I α : Type} [Preorder J] [Fintype J] [DecidableEq J] {L : Layout K J} {Z V : Set Site}

@[simps] def Rep.lim (W : ℕ → Rep F J) : Rep (Star F) J where
  f w' w := Twigs.limOp _ fun n => (W n).f w' w
  zero n := by simp only [Rep.zero _ n]; exact map_zero _
  mul a b := by rw [← map_mul]; exact congrArg _ (funext fun n => (W n).mul a b)
  orth _ _ n := by rw [← map_mul, ← map_zero (Twigs.limOp _)]; exact congrArg _ (funext fun i => (W i).orth _ _ n)

theorem limOp_const (c : Op F) : Twigs.limOp (hyperfilter ℕ) (fun _ => c) = star c := Op.graph_inj.1 (by simp [Twigs.graph_limOp])

theorem smul_limOp (g : Perm Site) (x : ℕ → Op F) : g • Twigs.limOp (hyperfilter ℕ) x = Twigs.limOp _ (g • x ·) := Op.graph_inj.1 (by simp [Twigs.graph_limOp])

theorem op_map_comp {K F : Lin} [Sited K] [Sited F] [Sited N] (e : SitedFieldEmbedding K F) (j : SitedFieldEmbedding F N) (c : Op K) : c.map (j.comp e).toHom = (c.map e.toHom).map j.toHom :=
  Op.graph_inj.1 (by simp)

omit [Preorder J] [DecidableEq J] in
theorem tendsto_value (f : ℕ → J → J → Op F) (C : ℕ → Matrix J J (Op F)) :
    Tendsto (fun n => ‖value (f n) (C n)‖) (hyperfilter ℕ) (𝓝 ‖value (fun w' w => Twigs.limOp (hyperfilter ℕ) (f · w' w)) (Twigs.limMat _ C)‖) := by
  convert Twigs.tendsto_norm_limOp (𝒰 := hyperfilter ℕ) (value (fun w' w n => f n w' w) (.of fun w' w n => C n w' w)) using 2
  exacts [by simp [value], by rw [map_value]; rfl]

namespace Stage

variable {m : I → ℕ} {ε : I → ℝ} (T : ∀ i, Stage L Z α (m i) (ε i)) {𝒰 : Ultrafilter I} [Sited N] (Λ : SitedUltraproduct 𝒰 (fun i => (T i).N) N) [Λ.Termwise]

def limits (V : Set Site) : Set (Op N) := limOp Λ '' {x | ∀ i, x.1 i ∈ gens (T i).j (Z ∪ L.shared) (entries (T i).f univ) V}

theorem on_gens {i x} : x ∈ gens (T i).j (Z ∪ L.shared) (entries (T i).f univ) V → On V x.graph :=
  Descent.on_gens fun _ ⟨a, _, v', v, e⟩ => e ▸ On.mono ((T i).liesOn a v' v) (union_subset_union_right _ inter_subset_right)

instance : SMul (Perm Site) (supportedOps fun i => (T i).N) := ⟨fun g x => ⟨(g • x.1 ·), let ⟨_, c, o⟩ := x.2; ⟨_, c.image g, fun i => on_smul (o i) g⟩⟩⟩

theorem lim_smul (g : Perm Site) (x) : limOp Λ (g • x) = g • limOp Λ x :=
  Op.graph_inj.1 (by rw [Op.graph_smul, graph_limOp, graph_limOp, ← Λ.lim_perm g x.2]; exact congrArg _ (funext fun _ => Op.graph_smul g))

def letters (small : Tendsto ε 𝒰 (𝓝 0)) : Letters (SitedUltraproduct.into Λ fun i => (T i).j.comp (udiag _ K)) where
  R := limits T Λ
  mono _ _ l := image_mono fun _ h i => (h i).imp (.imp fun _ => .imp_left (On.mono · l)) (.imp fun _ => .imp_left (·.trans l))
  smul := by
    rintro _ V g ⟨x, h, rfl⟩; refine ⟨g • x, fun i => (h i).imp ?_ ?_, lim_smul ..⟩
    exacts [fun ⟨c, o, e⟩ => ⟨_, on_smul o g, (op_map_smul ..).trans (congrArg _ e)⟩,
      fun ⟨h, l, a, m, e⟩ => ⟨g * h, (image_comp g h _).trans_le (image_mono l), a, m, (mul_smul ..).trans (congrArg _ e)⟩]
  «on» := by rintro _ V ⟨x, h, rfl⟩; exact graph_limOp Λ x ▸ Λ.on_lim x.2 (.of_forall fun i => on_gens T (h i))
  comm := by
    rintro _ _ V H ⟨x, a, rfl⟩ ⟨y, b, rfl⟩ d
    have := le_of_tendsto_of_tendsto' (tendsto_limOp Λ (x * y - y * x)) small.abs fun i => by
      change ‖x.1 i * y.1 i - y.1 i * x.1 i‖ ≤ _
      obtain ⟨c, o, e⟩ | ⟨g, l, u, m, e⟩ := a i; simp [← e, (commute_of_flat (T i).flat (On.compl o d.symm) (on_gens T (b i))).eq]
      obtain ⟨c, o, f⟩ | ⟨h, k, v, n, f⟩ := b i; simp [← f, (commute_of_flat (T i).flat (On.compl o d) (on_gens T (a i))).eq]
      exact e ▸ f ▸ ((T i).comm (d.mono l k) u m v n).trans (le_abs_self _)
    rw [map_sub, map_mul, map_mul] at this
    exact Op.graph_inj.1 (dist_le_zero.1 (by rw [Op.dist_graph]; grw [this]; simp))
  const {c V} v o := ⟨⟨fun i => (star c).map (T i).j.toHom, V, v, by simp [o]⟩, fun i => .inl ⟨star c, by simpa, rfl⟩, Op.graph_inj.1 (by simp [graph_limOp]; rfl)⟩
  swaps g V H s v c fix l fin := by
    obtain ⟨s, mem, fin', rfl⟩ := exists_subset_image_finite_and.1 ⟨s, l, fin, rfl⟩
    have b := (v.union (v.image g)).union c
    obtain ⟨Y, y, inf, d⟩ := exists_infinite_off b
    choose θ η on off inv sw using fun i => show ∃ θ η : Op (Star K), (∀ b, On ((V ∪ g '' V ∪ H) ∪ Y) (bif b then θ else η).graph) ∧ On Hᶜ θ.graph ∧ (θ * η = 1 ∧ η * θ = 1) ∧
        ∀ x ∈ s, θ.map (T i).j.toHom * x.1 i = g • x.1 i * θ.map (T i).j.toHom by
      obtain ⟨_, ⟨θ, rfl⟩, o, k⟩ := (T i).swaps v g (s := (fun x : supportedOps fun i => (T i).N => x.1 i) '' s) c fix (image_subset_iff.2 fun _ m => mem m i) (fin'.image _)
      obtain ⟨h, f, on⟩ := exists_ops_into (bif · then θ.1 else θ⁻¹.1) b inf d
      refine ⟨h • θ.1, h • θ⁻¹.1, fun b => by cases b; exacts [on false _ (by simp), on true _ (by simp)], On.mono (on_smul o h) ?_, by simp only [← smul_mul']; simp, fun x m => ?_⟩
      · rintro _ ⟨x, n, rfl⟩ m; exact n (h.injective (f _ (.inr m)) ▸ m)
      have o := on_gens T (mem m i)
      simpa [op_map_smul, smul_fixed o fun x m => f x (.inl (.inl m)), smul_fixed (on_smul o g) fun x m => f x (.inl (.inr m))] using congrArg (h • ·) (k _ ⟨x, m, rfl⟩)
    let x (b') : supportedOps fun i => (T i).N := ⟨fun i => Op.mapHom (T i).j.toHom (bif b' then θ i else η i), _, b.union y, fun i => by
      simpa only [Op.mapHom_apply, Op.graph_map] using (T i).j.on (on i b')⟩
    have m b : limOp Λ (x b) ∈ limits T Λ _ := ⟨_, fun i => .inl ⟨_, on i b, rfl⟩, rfl⟩
    refine ⟨_, _, b.union y, m true, graph_limOp Λ _ ▸ Λ.on_lim (x _).2 (.of_forall (by simpa [x])), ⟨_, m false, ?_⟩, forall_mem_image.2 fun a m => ?_⟩
    · simp only [← map_mul, ← (limOp Λ).map_one]; constructor <;> congr 1 <;> ext1 <;> funext i <;> simp [x, -Op.mapHom_apply, ← map_mul, inv]
    simp only [← lim_smul, ← map_mul]; exact congrArg _ (Subtype.ext (funext (sw · a m)))

omit [Λ.Termwise] in
theorem exists_depth {β : Type} [Finite β] {X : N.Sub β} (h : made (limits T Λ V) X) :
    ∃ n Y, Families.supported _ Y ∧ (∀ i, Depth (gens (T i).j (Z ∪ L.shared) (entries (T i).f univ) V) n (Y i)) ∧ Λ.lim Y = X := by
  refine h ⟨fun X => ∃ n Y, Families.supported _ Y ∧ (∀ i, Depth (gens (T i).j (Z ∪ L.shared) (entries (T i).f univ) V) n (Y i)) ∧ Λ.lim Y = X,
    ⟨_, _, Families.top _, fun _ => .top, Λ.lim_top⟩, ?_, ?_, ?_⟩ (forall_mem_image.2 fun x h => ?_)
  · rintro _ _ _ _ ⟨_, X, a, x, rfl⟩ ⟨_, Y, b, y, rfl⟩; exact ⟨_, _, Families.inf _ a b, fun i => (x i).inf (y i), Λ.lim_inf a b⟩
  · rintro _ _ _ _ f _ ⟨_, X, a, x, rfl⟩; exact ⟨_, _, Families.map _ a, fun i => (x i).map f, Λ.lim_map f a⟩
  · rintro _ _ _ _ f _ ⟨_, X, a, x, rfl⟩; exact ⟨_, _, Families.comap _ a, fun i => (x i).comap f, Λ.lim_comap f a⟩
  · exact ⟨_, fun i => (x.1 i).graph, x.2, fun i => .graph (h i), (graph_limOp Λ x).symm⟩

end Stage

theorem Layout.Narrow.exists_stage_lim [Fintype α] {e : SitedFieldEmbedding K F} {𝒢} (h : L.Narrow e 𝒢) {W : α → ℕ → Rep F J} (s : ∀ a, L.Slices (W a) 𝒢) (z : Z.Countable)
    (inf : Z.Infinite) (d : Disjoint L.shared Z) (u : Finset (Pair L Z × ℕ × (Bool ↪ α))) (m) {ε : ℝ} (p : 0 < ε) :
    ∃ T : Stage L Z α m (2 * ε), (∀ a, (Rep.lim (W a)).total / 2 - 2 * ε ≤ ‖T.E a‖) ∧ ∀ x ∈ u,
      ‖(List.ofFn fun t : Fin x.2.1 => x.1.G t • x.1.eval (T.j.comp (udiag _ K)) (T.f (x.2.2 false)).f (T.f (x.2.2 true)).f).prod‖ ≤
        ((‖x.1.eval ((udiag _ F).comp e) (Rep.lim (W (x.2.2 false))).f (Rep.lim (W (x.2.2 true))).f‖ + ε) / 4 + ε) ^ x.2.1 + ε + (x.2.1 * 2) ^ 2 * ε := by
  have t (φ : Pair L Z) (a b) : Tendsto (fun n => ‖φ.eval e (W a n).f (W b n).f‖) (hyperfilter ℕ) (𝓝 ‖φ.eval ((udiag _ F).comp e) (Rep.lim (W a)).f (Rep.lim (W b)).f‖) := by
    convert tendsto_value (F := F) (J := J × J) _ _ using 3; rfl
    refine congrArg₂ value ?_ ?_
    exacts [by ext1; ext1; simp only [both, Rep.lim_f, smul_limOp, ← map_mul]; rfl, Matrix.ext fun _ _ => (op_map_comp e _ _).trans (limOp_const (F := F) _).symm]
  obtain ⟨n, ⟨T, tot, le⟩, a, b⟩ := (((h.exists_stage s z inf d (fun x : u => x.1.1) (·.1.2.1) (·.1.2.2) m p).filter_mono Nat.hyperfilter_le_atTop).and
    ((eventually_all.2 fun a => (tendsto_finsetSum .univ fun v _ => Twigs.tendsto_norm_limOp (E := fun _ => F) (𝒰 := hyperfilter ℕ) fun n => (W a n).f v v).eventually_const_le (sub_lt_self _ p)).and
      (eventually_all.2 fun x : u => (t x.1.1 (x.1.2.2 false) (x.1.2.2 true)).eventually_le_const (lt_add_of_pos_right _ p)))).exists
  exact ⟨T, fun x => by linarith [tot x, show (Rep.lim (W x)).total - ε ≤ (W x n).total from a x], fun x m => (le ⟨x, m⟩).trans (by
    gcongr; exacts [add_nonneg (div_nonneg (op_nonneg _) (by simp)) p.le, b ⟨x, m⟩])⟩

set_option maxHeartbeats 400000 in
theorem Layout.Narrow.exists_flat [Fintype α] {e : SitedFieldEmbedding K F} {𝒢} (h : L.Narrow e 𝒢) {W : α → ℕ → Rep F J} (s : ∀ a, L.Slices (W a) 𝒢) (z : Z.Countable)
    (inf : Z.Infinite) (d : Disjoint L.shared Z) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (j : SitedFieldEmbedding K N) (f : α → Rep N J), FlatExt j ∧
      (∀ a, (f a).LiesOn (Z ∪ L.U ·) ∧ (Rep.lim (W a)).total / 2 ≤ (f a).total ∧ ∑ t, L.c t * ‖value (f a).f ((L.C t).map (·.map j.toHom))‖ ≤ 0) ∧
        ∀ (φ : Pair L Z) a b, a ≠ b → ‖φ.eval j (f a).f (f b).f‖ ≤ ‖φ.eval ((udiag _ F).comp e) (Rep.lim (W a)).f (Rep.lim (W b)).f‖ / 4 := by
  classical
  let r (φ : Pair L Z) a b := ‖φ.eval ((udiag _ F).comp e) (Rep.lim (W a)).f (Rep.lim (W b)).f‖
  let I := Finset (Pair L Z × ℕ × (Bool ↪ α)) × ℕ
  let ε (i : I) : ℝ := 1 / (i.2 + 1)
  let 𝒰 := Ultrafilter.of (atTop ×ˢ atTop : Filter I)
  have l : (𝒰 : Filter I) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have big := tendsto_snd.mono_left l
  have small : Tendsto ε 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp big
  choose T tot le using fun i : I => h.exists_stage_lim s z inf d i.1 i.2 (ε := ε i) (by positivity)
  have := Unbounded.of_tendsto big
  obtain ⟨M, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (.supported fun i => (T i).N)
  have := Λ.complete Families.closed_supported
  let A := Stage.letters T Λ (by simpa using small.const_mul 2)
  have c := z.union (L.countable_all.mono subset_union_right)
  have gen i a v' v : ((T i).f a).f v' v ∈ gens (T i).j (Z ∪ L.shared) (entries (T i).f univ) (Z ∪ L.shared) := .inr ⟨1, by simp, _, ⟨a, trivial, v', v, rfl⟩, one_smul ..⟩
  let x a v' v : supportedOps fun i => (T i).N := ⟨fun i => ((T i).f a).f v' v, _, c, fun i => Stage.on_gens T (gen ..)⟩
  let y a v' v : A.ring := ⟨limOp Λ (x a v' v), A.mem_ring c ⟨_, (gen · a v' v), rfl⟩⟩
  let k (c : Op K) : A.ring := ⟨_, A.const_mem c⟩
  let k' (c : Op K) : supportedOps fun i => (T i).N := ⟨fun i => (star c).map (T i).j.toHom, (exists_on c.graph).imp (by simp +contextual)⟩
  have kk c : (k c).1 = limOp Λ (k' c) := Op.graph_inj.1 (by simp [k, k', graph_limOp]; rfl)
  have on a v' v : On (Z ∪ L.U v' ∩ L.shared) (y a v' v).1.graph := graph_limOp Λ _ ▸ Λ.on_lim (x ..).2 (.of_forall fun i => (T i).liesOn a v' v)
  have val a t : (value (y a) ((L.C t).map k)).1 = limOp Λ (value (x a) ((L.C t).map k')) := by simp [value, kk, y]
  obtain ⟨N, _, _, _, j, ρ, flat, const, smul, good, bound⟩ := A.exists_field (FlatTheory.ultra Λ fun i => FlatTheory.trans flat_star (T i).flat) c
    (range fun a (t : α × L.β) => if t.1 = a then L.c t.2 else 0) (fun t => value (y t.1) ((L.C t.2).map k))
    (fun t => (map_value A.ring.subtype ..).symm.subst (motive := fun x => On _ (Op.graph x)) (value_mem (fun _ _ => A.on ⟨_, fun _ => gen .., rfl⟩) fun v' v =>
      On.inr (by simpa [k] using L.on_shared t.2 v' v))) (by
      rintro V v d β _ _ _ p q _ ⟨a, rfl⟩
      obtain ⟨m, X, sx, dx, rfl⟩ := Stage.exists_depth T Λ p; obtain ⟨n, Y, sy, dy, rfl⟩ := Stage.exists_depth T Λ q
      simp only [Fintype.sum_prod_type_right, ite_mul, zero_mul, Fintype.sum_ite_eq', val, graph_limOp]
      refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun t _ => .const_mul _ ?_) (by simpa using small.const_mul 2)
        ((big.eventually_ge_atTop _).mono fun i => (T i).good a v d (dx i) (dy i))
      obtain ⟨q, e⟩ := lim_turn Λ (value (x a) ((L.C t).map k')).2 sx
      exact (e ▸ Λ.tendsto_excess₂ q sy).congr (by simp [value, x, k']))
  have eq {a b} (m n) (e : ∀ i, a.1 i = b.1 i) : ρ ⟨limOp Λ a, m⟩ = ρ ⟨limOp Λ b, n⟩ := by simp only [Subtype.ext (funext e)]
  have mul a w v v' u : ρ (y a w v) * ρ (y a v' u) = ρ ⟨limOp Λ (x a w v * x a v' u), map_mul (limOp Λ) .. ▸ (y a w v * y a v' u).2⟩ :=
    (ρ.map_mul ..).symm.trans (congrArg ρ (Subtype.ext ((limOp Λ).map_mul ..).symm))
  have zero : 0 = ρ ⟨limOp Λ 0, by simp⟩ := by simp only [map_zero]; exact ρ.map_zero.symm
  let f a : Rep N J := ⟨fun v' v => ρ (y a v' v), fun n => zero ▸ eq _ _ fun i => ((T i).f a).zero n, fun p q => (mul ..).trans (eq _ _ fun i => ((T i).f a).mul p q),
    fun _ _ n => (mul ..).trans (zero ▸ eq _ _ fun i => ((T i).f a).orth _ _ n)⟩
  have prod {n} (g : Fin n → Perm Site) (b) : Tendsto (fun i => ‖(List.ofFn (g · • b.1 i)).prod‖) 𝒰 (𝓝 ‖(List.ofFn (g · • limOp Λ b)).prod‖) := by
    convert tendsto_limOp Λ (List.ofFn (g · • b)).prod using 3
    exacts [by simp only [SubmonoidClass.coe_list_prod, Pi.list_prod_apply, List.map_ofFn]; rfl, by simp [map_list_prod, comp_def, Stage.lim_smul]]
  refine ⟨N, _, ‹_›, ‹_›, j, f, flat, fun a => ⟨fun v' v => ?_, ?_, ?_⟩, fun φ a b ne => ?_⟩
  · obtain ⟨S, l, c, e⟩ := on a v' v
    exact ⟨S, l.trans (union_subset_union_right _ inter_subset_left), c, fun g h => by
      rw [← Op.graph_smul, ← smul]; congr 3; exact Op.graph_inj.1 ((Op.graph_smul g).trans (e g h))⟩
  · have t : (Rep.lim (W a)).total / 2 ≤ 1 := by linarith [(Rep.lim (W a)).total_le]
    have e : (1 - ∑ v, y a v v : A.ring).1 = limOp Λ (1 - ∑ v, x a v v) := by simp [y]
    have := bound (1 - ∑ v, y a v v) (Z ∪ L.shared) _ (sub_nonneg.2 t) (by simpa using Twigs.op_sub Twigs.op_one (Twigs.op_sum fun v => A.on ⟨x a v v, fun _ => gen .., rfl⟩)) fun n =>
      (exists_disjoint_copies (Fin n) c).imp fun g d => ⟨d, e ▸ le_of_tendsto_of_tendsto' (prod g _)
        (by simpa using (((small.const_mul 2).const_sub ((Rep.lim (W a)).total / 2)).const_sub 1).pow n) fun i => by
          have u : (1 - ∑ v, x a v v).1 i = Op.mapHom (T i).j.toHom (1 - (T i).E a) := by rw [map_sub, map_one]; simp [x, (T i).sum]
          have v : ‖1 - (T i).E a‖ = 1 - ‖(T i).E a‖ := by
            rw [← op_norm_map (T i).j.toEmb, ← op_norm_map (T i).j.toEmb, ← Op.mapHom_apply, map_sub, map_one, Op.mapHom_apply, ← (T i).sum, ← Op.rk_range,
              Op.range_one_sub (Rep.idempotents _).isIdempotentElem_sum, Op.rk_ker]
          simp only [u, Op.mapHom_apply, ← op_map_smul]; simp only [← Op.mapHom_apply]
          rw [← comp_def (Op.mapHom _), ← List.map_ofFn, ← map_list_prod, Op.mapHom_apply, op_norm_map,
            norm_prod_of_disjoint d fun t => on_smul (Twigs.op_sub Twigs.op_one (On.inl ((T i).on_E a))) _]
          simpa using pow_le_pow_left₀ (op_nonneg _) (v.trans_le (sub_le_sub_left (tot i a) 1)) n⟩
    rw [map_sub, map_one, map_sum] at this
    have k := Op.rank_add_le (1 - ∑ v, (f a).f v v) (∑ v, (f a).f v v)
    rw [sub_add_cancel, op_norm_one, norm_sum_idem (f a).idempotents] at k; linarith!
  · simpa [Fintype.sum_prod_type_right, map_value, comp_def, k, const] using good _ ⟨a, rfl⟩
  let sm (g : Perm Site) (a : A.ring) : A.ring := ⟨_, A.smul_mem g a.2⟩
  let B := value (both (sm (φ.g false) <| y a · ·) (sm (φ.g true) <| y b · ·)) (φ.C.map k)
  have o a v' v := On.mono (on a v' v) (union_subset_union_right Z (inter_subset_left.trans (L.U_subset v')))
  refine le_trans (le_of_eq (by simp only [B, value, both, map_sum, ρ.map_mul, Matrix.map_apply]; simp only [sm, smul, k, const]; rfl)) (bound B φ.S (r φ a b / 4) (div_nonneg (op_nonneg _) (by simp))
    (by simpa [B, Pair.eval, value, both] using On.mono (φ.on_eval (SitedUltraproduct.into Λ fun i => (T i).j.comp (udiag _ K)) le_rfl (o a) (o b)) sdiff_subset)
    fun n => ⟨(φ.G ·), fun _ _ n => φ.copies (Fin.val_injective.ne n), ?_⟩)
  rw [show B.1 = limOp Λ (value (both (φ.g false • x a · ·) (φ.g true • x b · ·)) (φ.C.map k')) by simp [B, value, both, kk, sm, y, Stage.lim_smul]]
  refine le_of_tendsto_of_tendsto (prod _ _) (by simpa using (((((small.const_add (r φ a b)).div_const 4).add small).pow n).add small).add (small.const_mul ((n * 2 : ℝ) ^ 2)) :
    Tendsto (fun i => ((r φ a b + ε i) / 4 + ε i) ^ n + ε i + (n * 2) ^ 2 * ε i) _ _) ?_
  obtain ⟨u, rfl, rfl⟩ : ∃ u : Bool ↪ α, u false = a ∧ u true = b := ⟨⟨(bif · then b else a), by simp [Injective, ne, ne.symm]⟩, rfl, rfl⟩
  filter_upwards [(tendsto_fst.mono_left l).eventually_ge_atTop {(φ, n, u)}] with i m
  convert le i _ (Finset.singleton_subset_iff.1 m) using 6
  simp [value, both, Pair.eval, op_map_comp, k']; rfl

end SteinbergForms.Descent
