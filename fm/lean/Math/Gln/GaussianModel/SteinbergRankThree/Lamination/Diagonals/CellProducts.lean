import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.JetDetermination
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.TaylorIdentities
import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.StrictInclusion

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] {a b : ι} {t ε : ℝ}

omit [Datum] in
theorem exists_inGraphs_gt {H : HaarGroup} {ψ : Profile H} {u : H} (l : t < ψ u) : ∃ A B, InGraphs ψ A B ∧ ∃ c > 0, c < A 1 ∧ c + t < B u := by
  have p := half_pos (sub_pos.2 l)
  obtain ⟨A, i, n, s⟩ := ((thin_inGraphs ψ p).and (thin_ne_zero.and (thin_support
    ((isOpen_lt (f := fun _ => t) (g := fun v => ψ.lower ((ψ u - t) / 2) (u * v)) continuous_const
      ((Divisor.continuous _).comp (by fun_prop))).mem_nhds
      (by simp only [Set.mem_ofPred_eq, mul_one, Divisor.lower_apply]; grind))))).exists
  obtain ⟨v, n⟩ := DFunLike.ne_iff.1 n
  obtain ⟨c, p, q⟩ := exists_between (lt_min ((A.nonneg v).lt_of_ne' n) (sub_pos.2 (s (subset_closure n))))
  exact ⟨_, _, i.about v⁻¹, c, p, by simpa [-Divisor.lower_apply, lt_sub_iff_add_lt] using q⟩

omit [Datum] in
theorem lt_of_le_lower {H : HaarGroup} {ψ : Profile H} {u : H} (p : 0 < ε) (q : 0 < t) (l : t ≤ ψ.lower ε u) : t < ψ u := by
  rw [Divisor.lower_apply] at l; grind

namespace Cuts

variable (L : Cuts K (ι → Hs) (ι → G))

theorem only_eq_zero_of_subset {s Z V} (m : MeasurableSet Z) (v : MeasurableSet V) (l : Z ∩ L.window ⊆ V) (e : L.only V s = 0) : L.only Z s = 0 := by
  rw [only_congr m (m.inter v) (by grind), ← only_only m v, e, map_zero]

def zeroAt (g : ι → G) : L.Sub where
  carrier := {s | ∃ V, IsOpen V ∧ g ∈ V ∧ L.only V s = 0}
  zero_mem' := ⟨.univ, by simp⟩
  add_mem' := by
    rintro s s' ⟨U, u, p, h⟩ ⟨V, v, q, k⟩
    have m := (u.inter v).measurableSet
    exact ⟨_, u.inter v, ⟨p, q⟩, by
      rw [map_add, L.only_eq_zero_of_subset m u.measurableSet (by grind) h, L.only_eq_zero_of_subset m v.measurableSet (by grind) k, add_zero]⟩
  smul_mem' := fun c s ⟨V, v, p, h⟩ => ⟨V, v, p, by rw [map_smul, h, smul_zero]⟩

variable {L} {s s' : L.Fun} {g : ι → G} {ψ A B C E : Profile 𝔾} {x : Point}

theorem only_eq_zero_of_zeroAt {Z V} (m : MeasurableSet Z) (c : IsClosed V) (l : Z ⊆ V) (h : ∀ g ∈ V, s ∈ L.zeroAt g) : L.only Z s = 0 := by
  obtain ⟨U, u, k, e⟩ : ∃ U, MeasurableSet U ∧ V ∩ closure L.window ⊆ U ∧ L.only U s = 0 := by
    refine (L.bounded.inter_left c).induction_on ⟨∅, by simp⟩ (by grind) ?_ fun g p => ?_
    · rintro _ _ ⟨U, u, p, h⟩ ⟨V, v, q, k⟩
      exact ⟨U ∪ V \ U, u.union (v.diff u), by grind, by
        simp only [only_union u (v.diff u) Set.disjoint_sdiff_right, LinearMap.add_apply, h, L.only_eq_zero_of_subset (v.diff u) v (by grind) k, add_zero]⟩
    obtain ⟨U, u, p, e⟩ := h g p.1
    exact ⟨U, nhdsWithin_le_nhds (u.mem_nhds p), U, u.measurableSet, le_rfl, e⟩
  exact L.only_eq_zero_of_subset m u ((Set.inter_subset_inter l subset_closure).trans k) e

theorem app_mem_zeroAt {A} (o : IsOper A) : s ∈ L.zeroAt g → L.app A s ∈ L.zeroAt g := fun ⟨V, v, p, e⟩ => ⟨V, v, p, by rw [only_app V o, e, map_zero]⟩

variable [DecidableEq ι]

theorem pointJets_pointJets {Z Z' y y' c d} (m : MeasurableSet Z) (m' : MeasurableSet Z') : L.pointJets a Z y c (L.pointJets b Z' y' d s) =
    L.only (eval a ⁻¹' Z ∩ eval b ⁻¹' Z') (L.along a (fun _ => y) c (L.along b (fun _ => y') d s)) := by
  rw [← only_only (measurable_pi_apply a m) (measurable_pi_apply b m')]; exact congrArg _ (only_app _ (isOper_point ..) _).symm

variable (L a b x A B) in
def pairKer : L.Sub := L.boxKer [a, b] (fun _ => x) fun c => if c = a then A else B

omit [Fintype ι] [DecidableEq ι] in
theorem isOpen_lt_onLeaf (A : Profile 𝔾) (t u) : IsOpen {g | t < A (onLeaf u g)} := isOpen_lt continuous_const (A.continuous.comp (continuous_onLeaf u))

theorem onCell_lt {u : Gt} {y} (e : u • x = point y) (A : Profile 𝔾) (t) : OnCell x A {g | t < A (onLeaf u g)} y t :=
  ⟨(isOpen_lt_onLeaf ..).measurableSet, u, e, fun _ (h : t < _) => h.le⟩

theorem zeroAt_of_graphKer {δ} (h : s ∈ L.graphKer a b ψ) (l : t < ψ (shift (g a) (g b) δ)) : L.along b (fun z => unitMat δ • z a) t s ∈ L.zeroAt g :=
  have o : IsOpen {g : ι → G | t < ψ (shift (g a) (g b) δ)} := isOpen_lt continuous_const (ψ.continuous.comp (by fun_prop))
  ⟨_, o, l, mem_graphKer.1 h δ t _ o.measurableSet fun _ (h : t < _) => h.le⟩

theorem zeroAt_of_boxKer {u : Gt} {y} (h : s ∈ L.boxKer [a] (fun _ => x) fun _ => A) (e : u • x = point y) (l : 0 < t → t < A (onLeaf u (g a))) :
    L.along a (fun _ => y) t s ∈ L.zeroAt g := by
  obtain p | p := le_or_gt t 0
  · simp [along_of_nonpos p]
  have o := (isOpen_lt_onLeaf A t u).preimage (continuous_apply (A := fun _ => G) a)
  exact ⟨_, o, l p, mem_boxKer.1 h _ _ _ fun _ _ => onCell_lt e A t⟩

theorem box_mem_zeroAt {y y' c d} (m : s ∈ L.zeroAt g) : L.along a (fun _ => y) c (L.along b (fun _ => y') d s) ∈ L.zeroAt g :=
  app_mem_zeroAt (isOper_point a y c) (app_mem_zeroAt (isOper_point b y' d) m)

theorem box_add_mem_zeroAt {γ : GL (Fin 3) ℚ_[ℓ]} {y : Hs} {c d r : ℝ} (n : a ≠ b) (r₀ : 0 ≤ r) (l : r ≤ c) (d₀ : 0 ≤ d)
    (i₁ : L.along a (fun _ => y) r (s + s') ∈ L.zeroAt g) (i₂ : L.along b (fun z => γ • z a) (c + d - r) s ∈ L.zeroAt g)
    (i₃ : L.along b (fun _ => γ • y) (c + d) s' ∈ L.zeroAt g) : L.along a (fun _ => y) c (L.along b (fun _ => γ • y) d (s + s')) ∈ L.zeroAt g := by
  have e₁ := box_mul_graph (L := L) (γ := γ) (y := y) (t := c + d - r) n (r₀.trans l) d₀ r₀ (by linarith) (by ring)
  have e₂ := box_graph_mul_point (L := L) (γ := γ) (y := y) (t := c + d - r) n (r₀.trans l) d₀
  have p {s} (m : s ∈ L.zeroAt g) : L.along b (fun z => γ • z a) (c + d - r) s ∈ L.zeroAt g := app_mem_zeroAt (isOper_graph a b γ _) m
  have q {s} (m : s ∈ L.zeroAt g) : (L.along a (fun _ => y) c * L.along b (fun _ => γ • y) d) s ∈ L.zeroAt g := box_mem_zeroAt m
  rw [← Module.End.mul_apply]
  generalize L.along a (fun _ => y) c * L.along b (fun _ => γ • y) d = Q, L.along b (fun z => γ • z a) (c + d - r) = P,
    L.along a (fun _ => y) r = R, L.along b (fun _ => γ • y) (c + d) = S at *
  have e₁ : Q (s + s' - R (s + s')) = Q (P (s + s' - R (s + s'))) := LinearMap.congr_fun e₁ _
  have e₂ : Q (P s') = Q (P (S s')) := LinearMap.congr_fun e₂ _
  rw [Q.map_sub, sub_eq_iff_eq_add, P.map_sub, Q.map_sub, P.map_add, Q.map_add (P s), e₂] at e₁
  rw [e₁]; exact add_mem (sub_mem (add_mem (q i₂) (q (p i₃))) (q (p i₁))) (q i₁)

theorem zeroAt_of_layer {u v : Gt} {y y' c d} (n : a ≠ b) (u₁ : u • x = point y) (v₁ : v • x = point y') (c₀ : 0 ≤ c) (d₀ : 0 ≤ d)
    (u₂ : c < C (onLeaf u (g a))) (v₂ : d < B (onLeaf v (g b))) (h : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v)
    (m : s ∈ L.graphKer a b ψ) (m' : s' ∈ L.boxKer [b] (fun _ => x) fun _ => E) (k : s + s' ∈ L.boxKer [a] (fun _ => x) fun _ => A) :
    L.along a (fun _ => y) c (L.along b (fun _ => y') d (s + s')) ∈ L.zeroAt g := by
  obtain ⟨δ, e, rfl⟩ := (smul_place_eq_iff (u := onLeaf v (g b) * (onLeaf u (g a))⁻¹) (g := g a) (g' := g b) (z := y) (z' := y')).1
    (by rw [place, place, ← u₁, ← v₁, smul_smul _ u, ← onLeaf, mul_smul, inv_smul_smul, onLeaf, mul_smul])
  obtain l | l := lt_or_ge c (A (onLeaf u (g a)))
  · rw [← Module.End.mul_apply, box_mul_point n]; exact box_mem_zeroAt (zeroAt_of_boxKer k u₁ fun _ => l)
  obtain ⟨h₁, h₂⟩ := h (onLeaf u (g a)) (onLeaf v (g b)) (l.trans_lt u₂) (d₀.trans_lt v₂)
  have q {A B C ψ : ℝ} (l : A ≤ c) (_ : c < C) (_ : d < B) (_ : C - A + B ≤ ψ) (_ : 0 ≤ c) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ c ∧ c + d - r < ψ ∧ (0 < r → r < A) :=
    (le_total (A - (B - d)) 0).elim (fun _ => ⟨0, le_rfl, c₀, by linarith, by simp⟩) fun p => ⟨_, p, by linarith, by linarith, fun _ => by linarith⟩
  obtain ⟨r, r₀, r₁, r₂, r₃⟩ := q l u₂ v₂ (h₁.trans_eq (congrArg ψ e)) c₀
  exact box_add_mem_zeroAt n r₀ r₁ d₀ (zeroAt_of_boxKer k u₁ r₃) (zeroAt_of_graphKer m r₂) (zeroAt_of_boxKer m' v₁ fun _ => (add_lt_add u₂ v₂).trans_le h₂)

theorem add_mem_pairKer (n : a ≠ b) (p : 0 < ε) (h : ∀ u v, A u < C u → 0 < B v → C u - A u + B v ≤ ψ (v * u⁻¹) ∧ C u + B v ≤ E v)
    (m : s ∈ L.graphKer a b ψ) (m' : s' ∈ L.boxKer [b] (fun _ => x) fun _ => E) (k : s + s' ∈ L.boxKer [a] (fun _ => x) fun _ => A) :
    s + s' ∈ L.pairKer a b (C.lower ε) (B.lower ε) x := by
  refine mem_boxKer.2 fun Z y t o => ?_
  obtain ⟨⟨z, u, u₁, u₂⟩, z', v, v₁, v₂⟩ := And.intro (o a (by simp)) (o b (by simp))
  simp only [n.symm, ite_true, ite_false] at u₂ v₂
  have c (A : Profile 𝔾) (a u) : IsClosed {g : ι → G | t a ≤ A (onLeaf u (g a))} :=
    isClosed_le continuous_const (A.continuous.comp ((continuous_onLeaf u).comp (continuous_apply a)))
  simp only [List.map, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply, pointJets_pointJets z z']
  refine only_eq_zero_of_zeroAt ((measurable_pi_apply a z).inter (measurable_pi_apply b z'))
    ((c (C.lower ε) a u).inter (c (B.lower ε) b v)) (fun g m => ⟨u₂ _ m.1, v₂ _ m.2⟩) fun g ⟨u₂, v₂⟩ => ?_
  obtain a₀ | a₀ := le_or_gt (t a) 0
  · rw [along_of_nonpos a₀]; exact zero_mem _
  obtain b₀ | b₀ := le_or_gt (t b) 0
  · rw [along_of_nonpos b₀, LinearMap.zero_apply, LinearMap.map_zero]; exact zero_mem _
  exact zeroAt_of_layer n u₁ v₁ a₀.le b₀.le (lt_of_le_lower p a₀ u₂) (lt_of_le_lower p b₀ v₂) h m m' k

theorem mem_graphKer_lower (n : a ≠ b) (p : 0 < ε) (h : ∀ x A B, InGraphs ψ A B → s ∈ L.pairKer a b A B x) : s ∈ L.graphKer a b (ψ.lower ε) := by
  refine mem_graphKer.2 fun δ t Z m l => only_eq_zero_of_zeroAt (V := {g | t ≤ ψ.lower ε (shift (g a) (g b) δ)}) m
    (isClosed_le continuous_const ((Divisor.continuous _).comp (by fun_prop))) l fun g l => ?_
  obtain t₀ | t₀ := le_or_gt t 0
  · simp [along_of_nonpos t₀]
  obtain ⟨A, B, i, c, c₀, u, v⟩ := exists_inGraphs_gt (lt_of_le_lower p t₀ l)
  have o₁ := isOpen_lt_onLeaf A c (G.toGt (g a))
  have o₂ := isOpen_lt_onLeaf B (c + t) (toGt δ * G.toGt (g a))
  have o := (o₁.preimage (continuous_apply (A := fun _ => G) a)).inter (o₂.preimage (continuous_apply b))
  refine ⟨_, o, ⟨by simpa [onLeaf] using u, by simpa [onLeaf, shift, mul_assoc] using v⟩,
    eq_zero_of_along (a := a) (by rw [only_only .univ o.measurableSet, Set.univ_inter]) c₀ fun y => ?_⟩
  have k := mem_boxKer.1 (h (place (g a) y) A B i) (fun k => if k = a then {h | c < A (onLeaf (G.toGt (g a)) h)} else
    {h | c + t < B (onLeaf (toGt δ * G.toGt (g a)) h)}) (fun k => if k = a then y else unitMat δ • y) (fun k => if k = a then c else c + t) (by
      simp only [List.forall_mem_cons, n.symm, ite_true, ite_false]
      exact ⟨onCell_lt (by simp [place]) .., onCell_lt (by simp [place, mul_smul, point_smul]) .., nofun⟩)
  simp only [List.map, List.prod_cons, List.prod_nil, mul_one, n.symm, ite_true, ite_false, Module.End.mul_apply,
    pointJets_pointJets o₁.measurableSet o₂.measurableSet] at k
  have e (V s) : L.along a (fun _ => y) c (L.only V s) = L.only V (L.along a (fun _ => y) c s) := (only_app _ (isOper_point ..) _).symm
  rw [e, ← Module.End.mul_apply (L.along ..), graph_mul_box n c₀.le t₀.le]
  simp only [Module.End.mul_apply]
  rw [← e]; exact (congrArg _ ((only_app _ (isOper_graph ..) _).trans ((congrArg _ k).trans (map_zero _)))).trans (map_zero _)

end Cuts

end SteinbergRankThree.Lam
