import Gln.GaussianModel.SteinbergRankThree.Separation.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Reduction.SmallKernels

noncomputable section
namespace SteinbergRankThree.Separation.Orbit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface.Ground.Tiny

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ}

def _root_.SteinbergRankThree.Separation.Val.toPoint (P : Val K) : Galois.Point K P.L.Res := .comp RankTwoForms.ValuedField.red P.emb.toPoint

theorem red_eq (P : Val K) (X : K.Sub ι) : P.red X = P.toPoint X := rfl

variable (K) in
def sound : Filter (Val K) := ⨅ (ι : Type) (_ : Finite ι) (X : K.Sub ι) (Y), (𝓝 (rk (X ⊓ Y))).comap fun P => rk (P.toPoint X ⊓ P.toPoint Y)

theorem tendsto_sound {I : Type*} {l : Filter I} {P : I → Val K} : Tendsto P l (sound K) ↔ BecomeGeneric l fun i => (P i).toPoint.toPPoint ⊤ := by
  simp only [sound, tendsto_iInf, tendsto_comap_iff]
  exact ⟨fun h ι _ X Y _ _ => h ι _ X Y, fun h _ _ _ _ => h trivial trivial⟩

theorem dist_relImage_le {L : Lin} [Tensor L] (x : Galois.Point K L) (R : K.Sub (ι ⊕ κ)) (X) : dist (x (R.relImage X)) ((x R).relImage (x X)) ≤
    2 * (rk ((x X).comap .fst ⊓ x R) - rk (X.comap .fst ⊓ R)) + (rk (R.relImage X) - rk ((x R).relImage (x X))) := by
  have a : exc ((x R).relImage (x X)) (x (R.relImage X)) ≤ exc ((x X).comap .fst ⊓ x R) (x (X.comap .fst ⊓ R)) :=
    (excess_mono₃ le_rfl (x.map_le ..)).trans (excess_map_le₃ ..)
  rw [excess_of_ge₂ (le_inf (x.le_comap inf_le_left) (x.mono inf_le_right)), x.rk_eq] at a
  rw [dist_eq_excess_add_excess]; simp only [excess_eq_rank_sub_rank_inf₂, x.rk_eq, inf_comm (x (R.relImage X))] at a ⊢; linarith

variable [Datum] [Complete K] {Z : Flow} {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ) {V : Set 𝔾} {b : ℝ}

def down : PartialFieldEmb 𝓜.v.const K := 𝓜.const.exists_inverse.choose.restrict 𝓜.const_eq.le

theorem is_const (X : K.Sub ι) : 𝓜.v.const (𝓜.const X) := 𝓜.const_eq.ge (𝓜.const.range_self X)

@[simp] theorem down_const (X : K.Sub ι) : down 𝓜 (𝓜.const X) = X := 𝓜.const.exists_inverse.choose_spec X

variable {𝓜}

theorem const_down {X : 𝓜.Fn.Sub ι} (c : 𝓜.v.const X) : 𝓜.const (down 𝓜 X) = X := by
  obtain ⟨X, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le c); rw [down_const]

def kernel (p : 𝓜.v.Tiny V b) (y : CMPoint) : K.Sub Unit := down 𝓜 (p.T.K (𝓜.cm y) p.ψ)

@[simp] theorem const_kernel (p : 𝓜.v.Tiny V b) (y) : 𝓜.const (kernel p y) = p.T.K (𝓜.cm y) p.ψ := const_down (𝓜.rational y _ p.mem _)

def kernels (p : ι → 𝓜.v.Tiny V b) (y : CMPoint) : K.Sub (ι × Unit) := .pi fun i => kernel (p i) y

@[simp] theorem const_kernels (p : ι → 𝓜.v.Tiny V b) (y) : 𝓜.const (kernels p y) = block p (𝓜.cm y) := by simp [kernels, Frame.block]

variable (𝓜 V b) in
def general : Filter (Val K × CMPoint) := (sound K).comap Prod.fst ⊓ ⨅ (n : ℕ) (p : Fin n → 𝓜.v.Tiny V b) (X),
  (𝓝 (rk (block p 𝓜.v.pt ⊓ 𝓜.const X))).comap fun q => rk (q.1.toPoint (kernels p q.2) ⊓ q.1.toPoint X)

theorem tendsto_general {I : Type*} {l : Filter I} {q : I → Val K × CMPoint} : Tendsto q l (general 𝓜 V b) ↔ Tendsto (q · |>.1) l (sound K) ∧
    ∀ n (p : Fin n → 𝓜.v.Tiny V b) X, Tendsto (fun i => rk ((q i).1.toPoint (kernels p (q i).2) ⊓ (q i).1.toPoint X)) l
      (𝓝 (rk (block p 𝓜.v.pt ⊓ 𝓜.const X))) := by
  simp only [general, tendsto_inf, tendsto_iInf, tendsto_comap_iff]; rfl

variable (𝓜 V b) in
theorem keeps : BecomeGeneric (general 𝓜 V b) fun q => q.1.toPoint.toPPoint ⊤ := tendsto_sound.1 (tendsto_general.1 tendsto_id).1

section
variable {n : ℕ} (p : Fin n → 𝓜.v.Tiny V b)

theorem tendsto_meet {X X'} (h : NearValues (general 𝓜 V b) (fun q => q.1.toPoint.toPPoint ⊤) X X') :
    Tendsto (fun q => rk (q.1.toPoint (kernels p q.2) ⊓ X' q)) (general 𝓜 V b) (𝓝 (rk (block p 𝓜.v.pt ⊓ 𝓜.const X))) :=
  ((tendsto_general.1 tendsto_id).2 n p X).congr_dist <| squeeze_zero (fun _ => dist_nonneg)
    (fun q => (abs_rk_sub_le ..).trans ((dist_inf_inf ..).trans_eq (by simp))) h.tendsto

theorem tendsto_meet' (X) : Tendsto (fun q => rk (kernels p q.2 ⊓ X)) (general 𝓜 V b) (𝓝 (rk (block p 𝓜.v.pt ⊓ 𝓜.const X))) := by
  refine tendsto_const_nhds.squeeze (tendsto_meet p (.self trivial)) (fun q => ?_) fun q => q.1.toPoint.le_rk_inf ..
  simpa only [← 𝓜.const.rk_eq (_ ⊓ X), Hom.map_inf, const_kernels] using
    𝓜.v.rk_block_inf_le (fun i => (p i).mem) (fun i => (p i).fits.toWide) (is_const 𝓜 X) (𝓜.cm q.2)

theorem tendsto_relImage (R : K.Sub (Fin n × Unit ⊕ κ)) : Tendsto (fun q =>
    dist (q.1.toPoint (R.relImage (kernels p q.2))) ((q.1.toPoint R).relImage (q.1.toPoint (kernels p q.2)))) (general 𝓜 V b) (𝓝 0) := by
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_relImage_le ..) ?_
  have k := keeps 𝓜 V b
  have a := (tendsto_meet p (k.map (X := R) (.self trivial) .fst)).sub (tendsto_meet' p (R.map .fst))
  have b := (tendsto_meet p (k.comap (X := R) (.self trivial) .inl)).sub (tendsto_meet' p (R.comap .inl))
  convert (a.add b).add ((k.comap (X := R) (.self trivial) .inr).tendsto_rk.sub_const (rk (R.comap .inr))) using 2
  · simp only [PSpec.rk_comap_fst_inf, rk_relImage, Galois.Point.toPPoint_apply]; ring
  · simp

end

variable (𝓜) in
def Tame (Y : CMPoint → K.Sub ι) : Prop := ∃ (B : 𝓜.Fn.Sub ι) (X : _), 𝓜.v.Values B X ∧
  Tendsto (fun y => dist (X (𝓜.cm y)) (𝓜.const (Y y))) (𝓜.S.generic.comap 𝓜.cm) (𝓝 0)

variable {Y Y' : CMPoint → K.Sub ι}

theorem Tame.prod : Tame 𝓜 Y → Tame 𝓜 Y' → Tame 𝓜 fun y => (Y y).prod (Y' y) :=
  fun ⟨_, _, a, s⟩ ⟨_, _, b, t⟩ => ⟨_, _, a.prod b, by simpa using s.add t⟩

variable (v : V ∈ 𝓝 1) (b)
include v

theorem tendsto_generic : Tendsto Prod.snd (general 𝓜 V b) (𝓜.S.generic.comap 𝓜.cm) := by
  refine tendsto_comap_iff.2 (𝓜.v.le_generic (b := b) v 𝓜.frames_eq 𝓜.field_eq
    ((𝓜.dense (Classical.arbitrary Special).point).mono fun _ ⟨g, e⟩ => e ▸ (𝓜.rational _).smul g)
    (eventually_map.2 (.of_forall fun _ => 𝓜.rational _)) fun n p X c => tendsto_map' ?_)
  simpa only [← 𝓜.const.rk_eq (_ ⊓ down 𝓜 X), Hom.map_inf, const_kernels, const_down c, Function.comp_def] using tendsto_meet' p (down 𝓜 X)

theorem Tame.exists_expr (h : Tame 𝓜 Y) (e : 0 < ε) : ∃ (n : ℕ) (p : Fin n → 𝓜.v.Tiny V b) (R : K.Sub (Fin n × Unit ⊕ ι)), ∀ᶠ q in general 𝓜 V b,
    dist (Y q.2) (R.relImage (kernels p q.2)) ≤ ε ∧ dist (q.1.toPoint (Y q.2)) ((q.1.toPoint R).relImage (q.1.toPoint (kernels p q.2))) ≤ ε := by
  obtain ⟨B, X, a, t⟩ := h
  have d : 0 < ε / 3 := by positivity
  obtain ⟨n, p, R, c, k⟩ := 𝓜.v.exists_expr_tiny v b a d
  refine ⟨n, p, down 𝓜 R, ?_⟩
  filter_upwards [(tendsto_generic b v).eventually ((k.comap 𝓜.cm).and (t.eventually_lt_const d)), (tendsto_relImage p (down 𝓜 R)).eventually_lt_const d]
    with ⟨P, y⟩ ⟨k, t⟩ r
  have : dist (Y y) ((down 𝓜 R).relImage (kernels p y)) ≤ ε / 3 + ε / 3 := by
    rw [← 𝓜.const.dist_eq, Hom.map_relImage, const_down c, const_kernels]
    exact (dist_triangle_left ..).trans (add_le_add t.le k.le)
  exact ⟨by linarith, (dist_triangle ..).trans ((add_le_add ((P.toPoint.dist_le ..).trans this) r.le).trans (by linarith))⟩

theorem Tame.rk_inf_le (h : Tame 𝓜 Y) (X) (e : 0 < ε) : ∀ᶠ q in general 𝓜 V b, rk (q.1.toPoint (Y q.2) ⊓ q.1.toPoint X) ≤ rk (Y q.2 ⊓ X) + ε := by
  have d : 0 < ε / 4 := by positivity
  obtain ⟨n, p, R, h⟩ := h.exists_expr b v d
  have k := keeps 𝓜 V b
  have cut {L : Lin} (R : L.Sub (Fin n × Unit ⊕ ι)) A X : R.relImage A ⊓ X = (R ⊓ X.comap .snd).relImage A := by ext; simp; tauto
  have near {L : Lin} [Tensor L] {A B : L.Sub ι} {r} (h : dist A B ≤ r) := abs_le.1 ((abs_rk_sub_le A B).trans h)
  filter_upwards [h, (tendsto_relImage p (R ⊓ X.comap .snd)).eventually_le_const d,
    (k.inf (X := R) (.self trivial) (k.comap (X := X) (.self trivial) .snd)).tendsto.eventually_le_const d] with ⟨P, y⟩ ⟨a, b⟩ c d
  have a' := (near (dist_inf_inf (Y y) X (R.relImage (kernels p y)) X)).1
  have b' := (near (dist_inf_inf (P.toPoint (Y y)) (P.toPoint X) ((P.toPoint R).relImage (P.toPoint (kernels p y))) (P.toPoint X))).2
  replace c := (near c).1
  replace d := (near ((dist_relImage ..).trans (add_le_add d (dist_self (P.toPoint (kernels p y))).le))).1
  simp only [cut, dist_self, Galois.Point.toPPoint_apply, P.toPoint.rk_eq] at a b c d a' b' ⊢
  linarith

theorem Tame.dist_le (h : Tame 𝓜 Y) (h' : Tame 𝓜 Y') (e : 0 < ε) :
    ∀ᶠ q in general 𝓜 V b, dist (Y q.2) (Y' q.2) ≤ dist (q.1.red (Y q.2)) (q.1.red (Y' q.2)) + ε := by
  have r {L : Lin} [Tensor L] (A B : L.Sub ι) : rk (A.prod B ⊓ relOfMat 1) = rk (A ⊓ B) := by
    rw [← rk_map_eq (f := .pull (Sum.elim id id)) (X := A ⊓ B) fun w _ z => funext fun i => by simpa using congrFun z (.inl i)]
    congr 1; ext w; simp [relOfMat, funext_iff]
    constructor
    · exact fun ⟨⟨a, b⟩, e⟩ => ⟨_, ⟨a, by convert b using 1; ext; simp_all [sub_eq_zero]⟩, by simp_all [sub_eq_zero]⟩
    · rintro ⟨u, m, a, b⟩; simpa [← a, ← b, Function.comp_def]
  filter_upwards [(h.prod h').rk_inf_le b v (relOfMat 1) (half_pos e)] with q l
  rw [q.1.toPoint.map_prod, q.1.toPoint.map_relOfMat, r, r] at l
  simp only [rk_inf_eq_dist, q.1.toPoint.rk_eq, red_eq] at l ⊢; linarith

end SteinbergRankThree.Separation.Orbit
