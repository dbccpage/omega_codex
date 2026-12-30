import Gln.GaussianModel.Varieties.Relation.LipschitzBound

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open RamanujanBound (IsHard)
open Fintype (card)
variable {S : Blocks} {F R C J K α ι κ : Type} [OpField F] [OpField R] [Ring C] [Fintype K] [Fintype α] [Fintype ι] [Fintype κ]

namespace Marked
variable {V : K → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)] (y : ∀ k, Marked R R J (V k)) {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def sum : Marked R R J (∀ k, V k) where
  act :=
    { toFun c := .piMap fun k => (y k).act c
      map_one' := LinearMap.ext fun _ => funext fun _ => by simp
      map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp
      map_zero' := LinearMap.ext fun _ => funext fun _ => by simp
      map_add' _ _ := LinearMap.ext fun _ => funext fun _ => by simp }
  top := .pi .univ (y · |>.top)
  mark j := .pi .univ (y · |>.mark j)
  act_top c _ m k t := (y k).act_top c (m k t)
  act_mark c _ _ m k t := (y k).act_mark c (m k t)

instance [∀ k, FinDim R (y k).top] : FinDim R (sum y).top :=
  .of_injective (.pi fun k => (LinearMap.proj k).restrict (p := (sum y).top) (q := (y k).top) fun _ m => m k trivial) fun _ _ e => Subtype.ext (funext fun k => congr(($e k).1))

theorem rdim_sum_top_eq_sum [∀ k, FinDim R (y k).top] : rdim R (sum y).top = ∑ k, rdim R (y k).top :=
  (realModuleDim_congr (N := ∀ k, (y k).top) { toFun r k := ⟨_, r.2 k trivial⟩, invFun r := ⟨(r ·), fun k _ => (r k).2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }).trans (realModuleDim_pi _)

omit [Fintype K] in
theorem mem_sum_cond {j v} : v ∈ (sum y).cond j ↔ ∀ k, v k ∈ (y k).cond j := by cases j <;> simp [sum, funext_iff]

theorem dim_sum [∀ k, FinDim R (y k).top] (W : Conds J R α) : (sum y).dim W = ∑ k, (y k).dim W := by
  have mem (r) : r ∈ (sum y).sol W ↔ ∀ k, (r · k) ∈ (y k).sol W := by
    simp only [mem_sol, mem_sum_cond, forall_and, form_apply, Finset.sum_apply]
    exact and_congr ⟨fun h k a => h a k trivial, fun h a k _ => h k a⟩ ⟨fun h k c m => h c m k, fun h c m k => h k c m⟩
  exact (realModuleDim_congr (M := (sum y).sol W) (N := ∀ k, (y k).sol W)
    { toFun r k := ⟨_, (mem r.1).1 r.2 k⟩, invFun r := ⟨fun a k => (r k).1 a, (mem _).2 (r · |>.2)⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }).trans (realModuleDim_pi _)

theorem Plain.sum (h : ∀ k, (y k).Plain) : (sum y).Plain := by
  choose β _ a b ba la lb using (h · |>.free)
  refine ⟨fun j => ?_, Σ k, β k, inferInstance, .pi fun p => LinearMap.proj (R := R) (φ := fun _ => R) p.2 ∘ₗ a p.1 ∘ₗ LinearMap.proj (R := R) (φ := V) p.1,
    .pi fun k => b k ∘ₗ .funLeft R R (⟨k, ·⟩), fun v m => funext fun k => by exact ba k _ (m k trivial),
    fun c v => funext fun p => congrFun (la ..) p.2, fun c r => funext fun k => lb k c _⟩
  rw [show (Marked.sum y).part j = .pi .univ (y · |>.part j) by cases j; exacts [rfl, SetLike.coe_injective Set.pi_inter_distrib.symm]]
  exact Submodule.fg_pi (h · |>.fg j)

def Closed (A : Submodule R M) : Prop := ∀ B : Submodule R M, B.FG → (B ⊓ A).FG

theorem closed_ker [Module.Projective R N] (f : M →ₗ[R] N) : Closed f.ker := fun B h => by
  have := Module.Finite.of_fg h
  rw [← Submodule.map_comap_subtype, ← LinearMap.ker_comp]; exact (Module.Finite.iff_fg.1 inferInstance).map _

def sub (x : Marked R C J M) (s : Finset J) (w : Option J → C) (P : Conds J C α) (o : α → C) : ℝ := rdim R ↥((x.sol P).map (x.form o) ⊓ x.solve s w)

theorem sub_eq (x : Marked R C J M) [FinDim R x.top] (s w) (P : Conds J C α) (o) : x.sub s w P o = x.dim (P ∪ .ofTuple s w o) - x.dim (insert (none, o) (P ∪ .ofTuple s w o)) := by
  rw [sub, ← map_sol_tuple, rdim_map_form_eq_dim_sub]

theorem pair_kernel_eq (s : Finset J) (w f : Option J → F) (ψ) :
    pair s w (kernel f ψ) = pair (s.disjSum {none}) (·.elim (w none) (Sum.elim (fun j => w (some j)) 1)) (·.elim (f none) (Sum.elim (fun j => f (some j)) fun _ : Option J => ψ)) := by
  rw [pair_kernel, pair, Omega.solve_left]; rfl

end Marked

variable [Algebra Qbar F] [Algebra Qbar R]

namespace Omega

theorem closed_marks (u) (m : S.Mark) {M : Type} [AddCommGroup M] [Module R M] (f : κ → M →ₗ[R] R ⊗[Qbar] S.Ring) {A : Submodule R M}
    (h : ∀ v, v ∈ A ↔ ∀ k, f k v ∈ (S.marked R u).mark m) : Closed A := by
  convert closed_ker (.pi fun k => (((m.ideal u).map S.reduce).restrictScalars Qbar).mkQ.baseChange R ∘ₗ f k)
  exact Submodule.ext fun v => (h v).trans (.trans (forall_congr' fun k => (lTensor_exact R (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) _).symm) funext_iff.symm)

theorem plain_sheaf (n) {P : Problem S R α} (fin : P.Finite) (d) (f : Matrix ι κ _) : (sheaf n P d f).Plain := by
  have top : (free ι (stage S R n) n (solutions n spare P) d).FG := by
    induction P, fin using Set.Finite.induction_on with
    | empty =>
      rw [show solutions n spare ∅ = ⊤ from eq_top_iff.2 fun _ _ => mem_solutions.2 (by simp)]
      simpa [cross] using Submodule.fg_pi fun _ : α => show (rows S R (ι × (stage S R n).μ) (S.degree n d)).FG from Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 inferInstance
    | @insert w P _ _ ih =>
      let L (k : ι × (stage S R n).μ) := (S.marked R 1).form (spare <| w.2 ·) ∘ₗ (LinearMap.proj (R := R) (φ := fun _ => R ⊗[Qbar] S.Ring) k).compLeft α
      convert closed_marks (S.units n) w.1 L (A := ⨅ k, .comap (L k) ((S.marked R (S.units n)).mark w.1)) (fun _ => Submodule.mem_iInf _) _ ih
      ext; simp [mem_cross, mem_solutions, L, forall_and, -Prod.forall]; tauto
  replace top : (sheaf n P d f).top.FG := closed_ker _ _ top
  obtain ⟨ψ, e⟩ := exists_coordinates (R := R) (S.degree n d)
  have mark (p) : Closed ((sheaf n P d f).mark p) :=
    closed_marks _ p.mark (fun k : α × _ => ⟨⟨fun r => r k.1 k.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ => sheaf_mark.trans Prod.forall'.symm
  exact ⟨fun | none => top | some p => mark p _ top,
    (α × ι × (stage S R n).μ) × S.Index (S.degree n d), inferInstance,
    ⟨⟨fun r p => value (ψ p.2) (r p.1.1 p.1.2), fun _ _ => funext fun _ => map_add ..⟩, fun c r => funext fun p => (value (ψ p.2)).map_smul c (r p.1.1 p.1.2)⟩,
    .pi fun a => .pi fun k => combo R (S.basis _ · |>.1) ∘ₗ .funLeft R R ((a, k), ·), fun v m => funext₂ fun a k => (combo_apply ..).trans (e _ ((mem_cross.1 m.1).1 a k trivial)),
    fun c v => funext fun p => show value (ψ p.2) (v p.1.1 p.1.2 * odds c ⊗ₜ 1) = value (ψ p.2) (v p.1.1 p.1.2) * odds c by induction v p.1.1 p.1.2 <;> simp [add_mul, *],
    fun c r => funext₂ fun a k => (Blocks.combo_mul _ (r <| ⟨(a, k), ·⟩) _).symm⟩

end Omega

namespace Germs
open Omega
variable {γ : Germs F R} {V V' : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)] {w : ℕ → ℝ}
  {x : ∀ i, Marked R R J (V i)} [∀ i, FinDim R (x i).top] {y : ∀ i, Marked R R J (V' i)} [∀ i, FinDim R (y i).top] {c : ℝ} {f g : Option J → F}

theorem IsModel.tendsto_sub' (h : γ.IsModel w x c f) (s) {v : Option J → F} {l : ℕ → Option J → R} (is : ∀ j, γ.HasGerm (l · j) (v j)) {P : Conds J F α} (fin : P.Finite) (o) :
    Tendsto (fun i => (x i).sub s (l i) (P.map (γ.lift · i)) (fun a => γ.lift (o a) i) / w i) γ.filter (𝓝 (c * (ofTuple f).sub s v P o)) := by
  have e (a : FreeRing (F ⊕ Option J)) : γ.HasGerm (fun i => FreeRing.lift (Sum.elim (γ.lift · i) (l i)) a) (FreeRing.lift (Sum.elim id v) a) := by
    induction a using FreeRing.induction_on with
    | neg_one => simpa using (HasGerm.one (γ := γ)).neg
    | of a => simp only [FreeRing.lift_of]; cases a; exacts [γ.is_lift _, is _]
    | add _ _ a b => unfold HasGerm at *; simp only [map_add, ← a, ← b]; exact map_add (UltraPower.mk γ.filter) _ _
    | mul _ _ a b => simpa using a.mul b
  let φ (a : F) : FreeRing (F ⊕ Option J) := .of (.inl a)
  let Q := P.map φ ∪ .ofTuple s (.of <| .inr ·) (φ <| o ·)
  have u : Q.Finite := (fin.image _).union (Conds.uses_ofTuple ..).1
  have key {R V : Type} [OpField R] [AddCommGroup V] [Module R V] (x : Marked R R J V) [FinDim R x.top] (l : F → R) (v) :
      x.sub s v (P.map l) (l <| o ·) = x.dim (Q.map (FreeRing.lift (Sum.elim l v))) - x.dim (Conds.map (FreeRing.lift (Sum.elim l v)) (insert (none, (φ <| o ·)) Q)) := by
    simp [sub_eq, Q, φ, Conds.map, Set.image_insert_eq, Set.image_union, Conds.ofTuple, Set.image_image, Function.comp_def, Prod.map]
  have := (h.tendsto_dim u e).sub (h.tendsto_dim (u.insert (none, (φ <| o ·))) e)
  simpa only [← sub_div, ← mul_sub, ← key, show P.map id = P from Set.image_id _, id] using this

theorem IsModel.tendsto_sub (h : γ.IsModel w x c f) (s v) {P : Conds J F α} (fin : P.Finite) (o) :
    Tendsto (fun i => (x i).sub s (γ.stage v i) (P.map (γ.lift · i)) (fun a => γ.lift (o a) i) / w i) γ.filter (𝓝 (c * (ofTuple f).sub s v P o)) :=
  h.tendsto_sub' s (fun _ => γ.is_lift _) fin o

theorem pair_emb_mean [Countable J] {e : F} (i : e * e = e) (s v) : pair s v (γ.emb <| mean e f g ·) = ‖e‖ * pair s v (γ.emb <| f ·) + (1 - ‖e‖) * pair s v (γ.emb <| g ·) := by
  rw [show (γ.emb <| mean e f g ·) = mean (γ.emb e) (γ.emb <| f ·) (γ.emb <| g ·) from funext fun j => by
    simp only [mean, mix, ← γ.emb.coe_toOpHom, odds, evens, map_add, map_mul, map_sub, map_one, map_copyAlong], pair_mean (by rw [← map_mul, i]), Neumann.norm_map]

variable [Countable J]

theorem IsRational.sum {V : ℕ → K → Type} [∀ i k, AddCommGroup (V i k)] [∀ i k, Module R (V i k)] {y : ∀ i k, Marked R R J (V i k)} [∀ i k, FinDim R (y i k).top]
    (h : ∀ k, γ.IsRational w (y · k)) : γ.IsRational w fun i => Marked.sum (y i) := fun s => by
  suffices ∀ t : Finset K, ∀ ε > 0, ∃ c > 0, ∃ f, ∀ᶠ i in γ.filter, ∀ v, |(∑ k ∈ t, rdim R ((y i k).solve s v)) / w i - c * pair s v (γ.stage f i)| ≤ ε by
    simpa only [isNear_iff, rdim_solve_eq_dim, dim_sum] using this .univ
  intro t
  induction t using Finset.cons_induction with
  | empty => exact fun ε pos => ⟨ε, pos, 0, .of_forall fun i v => by simpa [abs_of_pos pos, abs_of_nonneg pair_nonneg, pos] using pair_le_one⟩
  | cons k t _ ih =>
    intro ε pos
    obtain ⟨c, p, f, a⟩ := h k s (ε / 3) (by positivity)
    obtain ⟨d, q, g, b⟩ := ih (ε / 3) (by positivity)
    obtain ⟨e, i, n⟩ := exists_idempotent F (div_nonneg p.le (add_pos p q).le) ((div_le_one (add_pos p q)).2 (by linarith))
    have key (v) : (c + d) * pair s v (γ.emb <| mean e f g ·) = c * pair s v (γ.emb <| f ·) + d * pair s v (γ.emb <| g ·) := by
      rw [pair_emb_mean i, n]
      field_simp; ring
    refine ⟨c + d, by positivity, mean e f g, eventually_forall_of_seq fun v => ?_⟩
    filter_upwards [isNear_iff.1 a, b, (((γ.tendsto_pair s v (mean e f g)).const_mul (c + d)).sub (((γ.tendsto_pair s v f).const_mul c).add
      ((γ.tendsto_pair s v g).const_mul d))).abs.eventually_le_const (u := ε / 3) (by simpa [key])] with i a b l
    specialize a (v i); specialize b (v i)
    rw [Finset.sum_cons, add_div]; rw [abs_le] at *; constructor <;> linarith

variable [IsHard (lin R)]

theorem IsModel.maps (h : γ.IsModel w x c f) (plain : ∀ i, (x i).Plain) (big : ∀ i, ∃ N > 0, (N : ℕ) = c * w i ∧ rdim R (x i).top ≤ N) (s) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in γ.filter, ∀ N : ℕ, N = c * w i → letI y := (ofTuple (γ.stage f i)).pi (Fin N); Maps s (N * ε) (x i) y 0 ∧ Maps s (N * ε) y (x i) fun _ => 2 * (N * ε) := by
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos ((s.card + 1) * 2)
  obtain ⟨δ, p, mod⟩ := exists_modulus R s p
  filter_upwards [isNear_iff.1 (h.2 s _ (mul_pos h.1 p))] with i near N eq
  obtain ⟨M, np, e, le⟩ := big i
  obtain rfl := Nat.cast_injective (e.trans eq.symm)
  have : NeZero M := ⟨np.ne'⟩
  have wp : w i ≠ 0 := right_ne_zero_of_mul (eq ▸ Nat.cast_ne_zero.2 np.ne')
  obtain ⟨g, maps⟩ := (plain i).exists_tuple (ι := Fin M) (by simpa)
  obtain ⟨a, b⟩ := maps s
  replace near (v) : |pair s v g - pair s v (γ.stage f i)| ≤ δ := by
    have e : rdim R ((x i).solve s v) = M * pair s v g := by
      have p := a.solve_le v; have q := b.solve_le v; simp [rdim_solve_pi_eq_card_mul] at p q; exact p.antisymm q
    simpa [e, eq, mul_right_comm _ (w i), wp, ← mul_sub, abs_of_pos h.1, h.1] using near v
  have key {f g : Option J → R} (h : ∀ v, |pair s v f - pair s v g| ≤ δ) : Maps s (M * ε) ((ofTuple f).pi (Fin M)) ((ofTuple g).pi (Fin M)) 0 :=
    let ⟨u, c⟩ := mod f g h
    (Maps.pi (η := ε) (k := 0) ⟨_, linear_evens f g u, (c.loss_le ..).trans (by linarith), fun _ => by
      rw [LinearMap.ker_eq_bot.2 (u.isUnit.map evens).mul_left_injective, inf_bot_eq]; simp⟩).mono (by simp) (by simp)
  exact ⟨(a.trans (key near)).mono (by simp) (by simp), ((key fun v => (abs_sub_comm ..).trans_le (near v)).trans b).mono (by simp) (by simp)⟩

theorem IsModel.transport (h : γ.IsModel w x c f) (k : γ.IsModel w y c g) (px : ∀ i, (x i).Plain) (py : ∀ i, (y i).Plain)
    (big : ∀ i, ∃ N > 0, (N : ℕ) = c * w i ∧ rdim R (x i).top ≤ N ∧ rdim R (y i).top ≤ N) (s) {ε : ℝ} (pos : 0 < ε) : ∃ η > 0, ∀ ψ, Carries s η f g ψ → ∀ t ⊆ s, ∀ v, ∀ᶠ i in γ.filter,
      ∃ G, (x i).Linear (y i) G ∧ (x i).loss (y i) s G ≤ ε * w i ∧ rdim R ↥((x i).solve t (γ.stage v i) ⊓ G.ker) ≤ (c * pair t v (kernel f ψ) + ε) * w i := by
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (9 * c)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p ((s.card + 1) * 2)
  refine ⟨η, q, fun ψ car t sub v => ?_⟩
  have near := Carries.eventually (s := s) (f := γ.stage f) (g := γ.stage g) (ψ := γ.lift ψ) γ.filter (by simp only [γ.mk_lift']; exact car.map γ.emb.toRingHom)
    ((lt_div_iff₀' (by positivity)).2 small)
  have lim : Tendsto (fun i => pair t (γ.stage v i) (kernel (γ.stage f i) (γ.lift ψ i))) γ.filter (𝓝 (pair t v (kernel f ψ))) := by
    simp only [pair_kernel_eq]; rw [← pair_emb γ.emb.toOpHom]
    convert Marked.tendsto_pair γ.filter _ _ _ using 3 <;> funext j <;> rcases j with _ | _ | _
    exacts [(γ.is_lift _).symm, (γ.is_lift _).symm, (HasGerm.one (γ := γ)).symm, (γ.is_lift _).symm, (γ.is_lift _).symm, (γ.is_lift _).symm]
  filter_upwards [near, lim.eventually_le_const (lt_add_of_pos_right _ p), h.maps px (fun i => (big i).imp (by tauto)) s p, k.maps py (fun i => (big i).imp (by tauto)) s p] with i car le a b
  obtain ⟨N, np, e, -⟩ := big i
  have wp : 0 < w i := pos_of_mul_pos_right (e ▸ Nat.cast_pos.2 np) h.1.le
  obtain ⟨G, lin, loss, ker⟩ := ((a N e).1.trans (Maps.pi (η := δ) (k := (pair s · (kernel (γ.stage f i) (γ.lift ψ i)))) ⟨_, linear_evens _ _ (γ.lift ψ i),
    (car.loss_le ..).trans_eq (by field_simp), fun _ => pair_kernel.ge⟩)).trans (b N e).2
  classical
  specialize ker fun j => if j ∈ t.insertNone then γ.stage v i j else 0
  dsimp only [pair, Pi.zero_apply] at ker le ⊢
  rw [solve_extend _ sub, solve_extend _ sub] at ker
  rw [Fintype.card_fin, e] at ker loss
  have := mul_pos (mul_pos h.1 wp) p
  exact ⟨G, lin, by nlinarith, by nlinarith [mul_pos h.1 wp]⟩

end Germs
end GaussianVarieties
