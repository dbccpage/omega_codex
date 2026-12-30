import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.ModerateOnFactors
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.IntersectionNumbers
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.HeightIndependence

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand Grand.Volume Grand.Toric
open GaussianFoundations.Laurent (Op Products OpField OpHom)
open Grand.Variety (Consts late)
open Grand.Lower (push cube)
open Grand.Count (sysMap Systems)
open FormsAsCovers.Powers (Factor Compositum)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

section
variable {K F I E E' : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [AddCommGroup E'] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰}
  {𝓜 : Monos E 𝓒} {m : ℕ} {Y : Numbers E m} {f : E' →+ E} {P : Val E → ℝ}

def comap (𝓜 : Monos E 𝓒) (f : E' →+ E) : Monos E' 𝓒 where
  Mono φ := 𝓜.Mono (f φ)
  exists_mono _ := 𝓜.exists_mono _
  mul a b := map_add f _ _ ▸ 𝓜.mul a b
  inv a := map_neg f _ ▸ 𝓜.inv a
  copy := 𝓜.copy
  zero a := 𝓜.zero (map_zero f ▸ a)

theorem below_comap {W A} (h : 𝓜.Below W (f '' A)) : (comap 𝓜 f).Below W A := fun N M a t => h N M a (Set.forall_mem_image.2 t)

theorem le_of_vol_pos {d : ℕ} {e : Fin d → E} (h : 0 < vol Y (cube e)) : m ≤ d := by
  suffices z : (∑ j, Chow.of (seg (e j))) ^ (d + 1) = 0 from not_lt.1 fun l => h.ne' <| by
    rw [Volume.vol, cube, Chow.of_sum fun _ _ => isToric_seg _, pow_eq_zero_of_le l z]; simp
  clear h
  induction d with
  | zero => simp
  | succ d ih => exact Fin.sum_univ_succ (M := Chow E) _ ▸ (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (Chow.of_posPart_sq _) ih (by omega)

theorem pos_of_shared {c d : ℕ} {e : Fin d → E} {f : Fin c → E} (i : Fin c → Fin d) (h : ∀ j Q, IsPolytope Q → vol Y (Q + seg (f j - e (i j))) = vol Y Q)
    (pos : 0 < vol Y (cube e + cube f)) : 0 < vol Y (cube e) := by
  have p := (Lower.isPolytope_cube e).nsmul (c + 1)
  have q (s : Finset _) : IsPolytope ((c + 1) • cube e + ∑ j ∈ s, seg (f j - e (i j))) := p.add (.sum fun _ _ => isPolytope_seg _)
  have eq (s : Finset _) : vol Y ((c + 1) • cube e + ∑ j ∈ s, seg (f j - e (i j))) = vol Y ((c + 1) • cube e) :=
    s.induction (by simp) fun j s n k => by rw [Finset.sum_insert n, add_comm (seg _), ← add_assoc, h _ _ (q s), k]
  refine pos_of_mul_pos_right (pos.trans_le (((Volume.vol_mono Y (by fun_prop) (q .univ) ?_).trans (eq _).le).trans
    (Lower.vol_nsmul _ (Lower.isPolytope_cube e) _).le)) (by positivity)
  rw [succ_nsmul', add_assoc, ← Fin.sum_const c (cube e), ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => le_trans (fun G => ?_) (add_le_add (Finset.single_le_sum (fun j _ => seg_nonneg (e j)) (Finset.mem_univ (i j))) le_rfl))
  simp only [seg, Pi.add_apply, map_sub]; grind

variable [Module ℚ E] [Module ℚ E']

theorem Counts.comap (c : Counts 𝓜 Y) (f : E' →+ E) : Counts (comap 𝓜 f) (Y.comap f) := fun P p => (c _ (p.comp f)).imp fun W h => by
  rw [Powers.Vol.points_comp p] at h
  exact ⟨⟨below_comap h.1.1, fun φ m => h.1.2 _ ⟨φ, m, rfl⟩⟩, Lower.vol_comap Y f p ▸ h.2⟩

theorem Holds.comap {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {H : Count.Sizes k} {σ : Op Ω →ₒ F} {Q} (q : IsPolytope Q)
    (h : Holds 𝓜 (push f Q) H σ) : Holds (comap 𝓜 f) Q H σ :=
  ⟨h.1, fun ε e => (h.2 ε e).imp fun _ => .imp_right fun h a g w => (h a g w).imp fun _ h => ⟨h.1, below_comap <| h.2.1.mono <| by
    rw [Lower.points_push f q]; exact (image_smul_set f.toRatLinearMap ..).ge, h.2.2⟩⟩

theorem Counts.vol_add_seg (c : Counts 𝓜 Y) {χ : E} (h : ∀ t : ℚ, 0 < t → 𝓜.Mono (t • χ) 1) (p : IsPolytope P) : vol Y (P + seg χ) = vol Y P := by
  obtain ⟨W, w, a⟩ := c P p
  have one : 𝓜.Fills 1 (points (seg χ)) := ⟨Monos.Fills.one.below.mono (by simpa [mem_points] using seg_nonneg χ), fun φ m a o => by
    obtain ⟨t, ⟨l, -⟩, rfl⟩ := mem_points_seg.1 m
    exact l.eq_or_lt.elim (fun e => 𝓜.zero (by simpa [← e] using o)) fun l => 𝓜.sub o (h t l)⟩
  have b := c.hasMult (p.add (isPolytope_seg χ)) (points_add p (isPolytope_seg χ) ▸ mul_one W ▸ w.mul one Apt.one.symm)
  obtain ⟨Λ, l, x, y⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (vol Y P)).and (eventually_ge_atTop (vol Y (P + seg χ))))).exists
  simpa [x, y] using (b Λ l).symm.trans (a Λ l)

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}
  {φ : Powers.Flow k} (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} (e : 𝓢.D = d)
  {Q : Val (∀ j, (𝓕 j).E) → ℝ}

theorem counts : Counts (𝓚.monos 𝓢) (𝓚.numbers 𝓢 e) := fun _ p => ((𝓚.filled 𝓢 e).fill p).imp fun _ f => ⟨f.1, 𝓚.hasMult 𝓢 e p f.1⟩

theorem vol_add_shared {i j ψ χ a b} (x : (𝓕 i).isUnits.Agrees ψ a) (y : (𝓕 j).isUnits.Agrees χ b)
    (same : ∀ n, 𝓚.emb i (a n).1.graph = 𝓚.emb j (b n).1.graph) (q : IsPolytope Q) :
    vol (𝓚.numbers 𝓢 e) (Q + seg (Pi.single j χ - Pi.single i ψ)) = vol (𝓚.numbers 𝓢 e) Q := (counts 𝓚 𝓢 e).vol_add_seg (p := q) fun t p => by
  obtain ⟨c, m, inv, -⟩ := (𝓚.monos 𝓢).inv (𝓚.mono_op 𝓢 ⟨_, x.flow (𝓕 i).stable p, rfl⟩)
  convert (𝓚.monos 𝓢).mul (𝓚.mono_op 𝓢 ⟨_, y.flow (𝓕 j).stable p, rfl⟩) m using 1
  · simp [Pi.single_smul, sub_eq_add_neg]
  refine inv.symm.trans (congrArg (· * c) (funext fun n => Op.graph_inj.1 ?_))
  simp only [Function.comp_apply, Laurent.graph_ofFEmb, graph_ofMap, Auto.graph_hom]
  exact (𝓚.flow i (Rat.cast_pos.2 p) _).trans ((congrArg _ (same n)).trans (𝓚.flow j (Rat.cast_pos.2 p) _).symm)

theorem holds (j) (const : ∀ A : Ω.Sub (Unit ⊕ Unit), k A → ∃ B, (𝓕 j).k B ∧ 𝓚.emb j B = A) (q : IsPolytope Q) (z : 0 ≤ Q)
    (pos : 0 < vol (𝓚.numbers 𝓢 e) Q) : Holds (𝓚.monos 𝓢) Q (𝓕 j).H (𝓚.op j) := by
  refine ⟨Set.ext fun a => .trans ⟨?_, fun m => ?_⟩ (const_iff k), fun ε p => ?_⟩
  · rintro ⟨a, m, rfl⟩; rw [Laurent.graph_ofFEmb]; exact 𝓚.const j m
  · obtain ⟨B, b, e⟩ := const _ m
    obtain ⟨x, rfl⟩ := (Laurent.range_graph_iff (𝓚.emb j)).1 ⟨B, trivial, e⟩
    exact ⟨x, show (𝓕 j).k x.graph from (𝓚.emb j).isometry.injective (e.trans (Laurent.graph_ofFEmb ..)) ▸ b, rfl⟩
  obtain ⟨θ, t, move⟩ := Volume.exists_move (K := Op k.lin) (F := Op Ω) (𝒰 := late) p
  obtain ⟨X, f⟩ := (𝓚.sized 𝓢 (𝓚.isRow R)).exists_fills q z
  have one : Powers.Vol.Holds (𝓚.monos 𝓢) X (points Q) := by simpa using f 1 one_pos
  have x : Systems k late X := let ⟨_, r, o, _⟩ := one; .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))
  have eq := 𝓚.hull_holds 𝓢 e q (add_pos pos pos) one
  refine (𝓢.small x (add_pos pos pos).le (half_pos (mul_pos t pos))).imp fun δ => .imp_right fun small a g w => ?_
  obtain ⟨s, s0, hs⟩ : ∃ s : ℚ, 0 < s ∧ 2 ^ a = s := ⟨_, by positivity, rfl⟩
  rw [show (2 : ℝ) ^ a = s by simp [← hs]] at w
  rw [hs]
  choose Y r using fun n => Lower.exists_spans (Exact.rich (𝓕 j).k) ![1, Place.mapOf (g n)]
  replace w : (𝓕 j).H.Within late Y s (s * δ) := w.mono fun n l =>
    ⟨((r n).cost_over_top_and_sys_eq_rels (Exact.rich _) (b := 0) isUnit_one).1, (tilt_le_of_spans (r n) (o := 0) isUnit_one (by positivity)).trans <| by
      simpa [tiltHt_neutral (Rat.cast_nonneg.2 s0.le) (Height.neutral _ (Class.HasMap.one (P := (𝓕 j).k.toClass)))] using l⟩
  replace r (n) : Rep k (sysMap (𝓚.emb j) (Y n)) ((1 ⊔ single (𝓚.op j ∘ g)) n) := by
    convert Powers.rep_emb (𝓚.const j) (Rep.of_spans (r n)); ext; simp [show ofMap (Place.mapOf (g n)) = g n from rfl, eq_comm, or_comm]
  replace w := 𝓚.small_emb j (δ := δ) (X := fun n => (𝓕 j).φ.flow (s : ℝ)⁻¹ (Y n)) (by simpa [s0.ne', s0.le] using w.flow (𝓕 j).stable.scales (t := (s : ℝ)⁻¹) (by positivity))
  obtain ⟨W, rep, o, fill, c⟩ : ∃ W, (∀ n, Rep k (φ.along s X n) (W n)) ∧ 1 ≤ W ∧ (𝓚.monos 𝓢).Fills W (s • points Q) ∧ Apt (1 ⊔ single (𝓚.op j ∘ g)) W :=
    have ⟨W, r, o, f⟩ := f s s0
    have ⟨i, c⟩ := exists_separatedFamilies_smul W (1 ⊔ single (𝓚.op j ∘ g))
    ⟨i • W, fun n => (r n).copy _, one_le_copy o i, f.copy i, c.symm⟩
  have mult : 𝓢.counter.HasMult W (s ^ d * vol (𝓚.numbers 𝓢 e) Q) := by
    convert 𝓚.hasMult 𝓢 e (q.ratCast_smul s0.le) (points_smul s0 Q ▸ fill)
    simp [Volume.vol, Chow.of_ratCast_smul q.toric, smul_pow, mul_div_assoc]
  obtain ⟨B, κ, i, base, reads⟩ := 𝓢.counter.bases (Set.countable_range ![W, single (𝓚.op j ∘ g) * W ⊔ W, single (𝓚.op j ∘ g)])
  replace reads (n) := (reads _ (Set.mem_range_self n)).1
  have l := o.trans (le_mul_of_one i _)
  refine ⟨W * B, l, fill.below.of_sub (.of_base i base (reads 0).apart), (move _ (single (𝓚.op j ∘ g)) W W B κ _ _ mult mult (by positivity) l
    (by simpa using ⟨c.mono le_sup_right, (reads 2).apart⟩) (reads 0) (reads 0) (reads 1) ?_).mono fun n ⟨σ, m, u, _, y, l, sub⟩ => ⟨σ, m, u, ?_⟩⟩
  · have flow := 𝓢.flow (w.systems.mul x) (add_pos pos pos).le s0
    rw [e, Real.rpow_natCast, mul_add] at flow
    rw [sup_comm, show W ⊔ single (𝓚.op j ∘ g) * W = (1 ⊔ single (𝓚.op j ∘ g)) * W by rw [sup_mul', one_mul]]
    refine ((𝓢.tail_eq (fun n => ?_) (le_sup_left.trans (le_mul_of_one o _)) (by positivity)).trans flow).trans_lt ?_
    · convert (r n).mul (rep n) (c.1 n)
      obtain ⟨N, A, h⟩ := (Y n).exists_rep
      simp [← h, ← 𝓚.flow j (Rat.cast_pos.2 s0), ← (𝓕 j).φ.emb_mul (Rat.cast_pos.2 s0) (inv_pos.2 (Rat.cast_pos.2 s0)), s0.ne', (𝓕 j).φ.emb_one]
    grw [small _ w, eq, min_le_left]
    linarith [show 0 < (s : ℝ) ^ d * (θ * vol (𝓚.numbers 𝓢 e) Q) by positivity]
  obtain ⟨b, i, _, ⟨t, rfl⟩, eq⟩ := Submodule.mem_sup.1 (sub (Submodule.subset_span (Finset.mul_mem_mul (Finset.mem_singleton_self _) (Finset.mem_singleton_self σ))))
  exact ⟨b, i, le_trans (by rw [sub_eq_of_eq_add' (a := 𝓚.op j (g n) * σ) eq.symm]; exact Laurent.rank_mul_le_left ..) l⟩

theorem exists_rulers_of_shared {𝓕 : Bool → Factor} (𝓚 : Compositum 𝓕 φ) {c : ℕ} {e : Fin d → (𝓕 true).E} {f : Fin c → (𝓕 false).E}
    (pos : 0 < vol (𝓕 true).numbers (cube e)) (pos' : 0 < vol (𝓕 false).numbers (cube f))
    (share : ∀ j, ∃ i a b, (𝓕 true).isUnits.Agrees (e i) a ∧ (𝓕 false).isUnits.Agrees (f j) b ∧ ∀ n, 𝓚.emb true (a n).1.graph = 𝓚.emb false (b n).1.graph) :
    ∃ R, ∀ 𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R), ∀ {m : ℕ} (eq : 𝓢.D = m), 0 < vol ((𝓚.numbers 𝓢 eq).comap (.single _ true)) (cube e) := by
  choose i u v agree agree' same using share
  have ruler {𝓕 : Factor} {d} {e : Fin d → 𝓕.E} (pos : 0 < vol 𝓕.numbers (cube e)) : ∃ R : 𝓕.Ruler, R.Q = cube e :=
    let ⟨X, fill, bd⟩ := 𝓕.isUnits.exists_fills 𝓕.stable (Lower.isPolytope_cube e) (Lower.cube_nonneg e)
    ⟨⟨_, Lower.isPolytope_cube e, Lower.cube_nonneg e, pos, X, fill, bd⟩, rfl⟩
  obtain ⟨R, a, b⟩ : ∃ R : ∀ j, (𝓕 j).Ruler, (R true).Q = cube e ∧ (R false).Q = cube f :=
    let ⟨R, a⟩ := ruler pos; let ⟨S, b⟩ := ruler pos'; ⟨Bool.rec S R, a, b⟩
  refine ⟨R, fun 𝓢 m eq => ?_⟩
  rw [Lower.vol_comap _ _ (Lower.isPolytope_cube e), Lower.push_cube]
  refine pos_of_shared (Y := 𝓚.numbers 𝓢 eq) (e := fun j => Pi.single true (e j)) (f := fun j => Pi.single false (f j)) i
    (fun j _ => vol_add_shared 𝓚 𝓢 eq (agree j) (agree' j) (same j)) (one_pos.trans_eq ((𝓚.vol_ruler 𝓢 eq).symm.trans ?_))
  rw [Fintype.sum_bool, a, b]
  exact congrArg _ (congrArg₂ _ (Lower.push_cube ..) (Lower.push_cube ..))

end FormsAsCovers.Graph.JointVariety
