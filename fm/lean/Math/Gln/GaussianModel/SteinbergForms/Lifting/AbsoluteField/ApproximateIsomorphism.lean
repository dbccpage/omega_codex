import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.PathModules

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle Function Topology
open Filter hiding curry
open RankTwoForms (ValuedField)
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [NeZero n] {U V : Set Site} {α β α' β' I : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
  [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β'] {x : ℝ} {l : Filter I}

omit [DecidableEq α] [DecidableEq β'] in
theorem apply_mem_off {X : K.Sub α} {g : K.Map β β'} (o : On U X) (p : On Uᶜ g.graph) {v : α → β → K.M} (h : ∀ q, (v · q) ∈ X) (r) : (fun p => g (v p) r) ∈ X := by
  obtain ⟨φ, e⟩ := exists_toOp K
  let f (q : β) : K.Map Unit Unit := ((Lin.Map.ofMat (.pull fun _ => r)).comp g).comp (.ofMat (.of fun v i => if i = q then v () else 0))
  have k q : (fun p => f q (fun _ => v p q) ()) ∈ X := by
    rw [← e (f q)]
    exact Laurent.Op.apply_mem (On.indep o (X := X) (show On Uᶜ (SteinbergRankThree.Bundles.DeFinettiTheory.toMap (φ _)).graph from (e _).symm ▸
      Class.HasMap.comp (Class.HasMap.comp (.ofMat _) p) (.ofMat _)) disjoint_compl_right) (h q)
  convert sum_mem (t := univ) fun q _ => k q with p
  conv_lhs => rw [← univ_sum_single (v p), map_sum]
  simp [f, ← Pi.single_apply]

def Close (ε : ℝ) (φ : K.Map α β) (ψ : K.Map β α) (X : K.Sub α) (Y : K.Sub β) : Prop := ∃ A B, exc X A ≤ ε ∧ exc Y B ≤ ε ∧ A ≤ X ∧ (∀ v ∈ X, φ v ∈ Y) ∧
  (∀ v ∈ A, φ v ∈ B ∧ ψ (φ v) = v) ∧ ∀ v ∈ B, ψ v ∈ A ∧ φ (ψ v) = v

def boxMap (f : K.Map α β) (g : K.Map α' β') : K.Map (α × α') (β × β') :=
  .comp (.ofMat (.pull Prod.swap)) (.comp (.pi fun _ => f) (.comp (.ofMat (.pull Prod.swap)) (.pi fun _ => g)))

@[simp] theorem boxMap_apply (f : K.Map α β) (g : K.Map α' β') (v z) : boxMap f g v z = f (fun p => g (fun q => v (p, q)) z.2) z.1 := by simp [boxMap]

theorem on_boxMap {f : K.Map α β} {g : K.Map α' β'} (o : On U f.graph) (p : On U g.graph) : On U (boxMap f g).graph :=
  Class.HasMap.comp (.ofMat _) (.comp (.pi fun _ => o) (.comp (.ofMat _) (.pi fun _ => p)))

theorem apply_comm {f : K.Map α β} {g : K.Map α' β'} (o : On U f.graph) (p : On Uᶜ g.graph) (v : α → α' → K.M) (a b) :
    f (fun p => g (v p) b) a = g (fun q => f (v · q) a) b := by
  have := apply_mem_off o p (v := Sum.elim v fun a q => f (v · q) a) (fun _ => by simp [Lin.Map.mem_graph]) b
  exact congrFun (Lin.Map.mem_graph.1 this) a

namespace Close
variable {φ : K.Map α β} {ψ : K.Map β α} {X X' : K.Sub α} {Y Y' : K.Sub β} {ε δ : ℝ} (h : Close ε φ ψ X Y)
include h

theorem mono (l : ε ≤ δ) : Close δ φ ψ X Y := let ⟨A, B, a, b, h⟩ := h; ⟨A, B, a.trans l, b.trans l, h⟩

theorem sup (k : Close δ φ ψ X' Y') : Close (ε + δ) φ ψ (X ⊔ X') (Y ⊔ Y') := by
  obtain ⟨⟨A, B, a, b, h⟩, A', B', a', b', k⟩ := And.intro h k
  refine ⟨A ⊔ A', B ⊔ B', (excess_sup_le₂ ..).trans (add_le_add ((excess_mono₃ le_rfl le_sup_left).trans a) ((excess_mono₃ le_rfl le_sup_right).trans a')),
    (excess_sup_le₂ ..).trans (add_le_add ((excess_mono₃ le_rfl le_sup_left).trans b) ((excess_mono₃ le_rfl le_sup_right).trans b')), sup_le_sup h.1 k.1, ?_, ?_, ?_⟩ <;>
      intro _ s <;> obtain ⟨v, p, w, q, rfl⟩ := Lin.Sub.mem_sup.1 s <;> simp only [map_add]
  exacts [Lin.Sub.mem_sup.2 ⟨_, h.2.1 v p, _, k.2.1 w q, rfl⟩,
    ⟨Lin.Sub.mem_sup.2 ⟨_, (h.2.2.1 v p).1, _, (k.2.2.1 w q).1, rfl⟩, by rw [(h.2.2.1 v p).2, (k.2.2.1 w q).2]⟩,
    ⟨Lin.Sub.mem_sup.2 ⟨_, (h.2.2.2 v p).1, _, (k.2.2.2 w q).1, rfl⟩, by rw [(h.2.2.2 v p).2, (k.2.2.2 w q).2]⟩]

theorem inf {Z : K.Sub Unit} (z : On U Z) (o : On Uᶜ φ.graph ∧ On Uᶜ ψ.graph) : Close ε φ ψ (X ⊓ Z.pow _) (Y ⊓ Z.pow _) := by
  obtain ⟨A, B, a, b, h⟩ := h
  have k {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] {f : K.Map α β} (o : On Uᶜ f.graph) {v} (m : v ∈ Z.pow α) : f v ∈ Z.pow β :=
    Lin.Sub.mem_pow.2 (apply_mem_off z o (v := fun _ => v) (Lin.Sub.mem_pow.1 m))
  have le {α : Type} [Fintype α] (X A Z : K.Sub α) : exc (X ⊓ Z) (A ⊓ Z) ≤ exc X A := (excess_mono₃ inf_le_left le_rfl : exc (X ⊓ Z) A ≤ _).trans_eq' (by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_right, inf_right_comm])
  exact ⟨A ⊓ Z.pow _, B ⊓ Z.pow _, (le ..).trans a, (le ..).trans b, inf_le_inf_right _ h.1, fun v p => ⟨h.2.1 v p.1, k o.1 p.2⟩,
    fun v p => (h.2.2.1 v p.1).imp_left (⟨·, k o.1 p.2⟩), fun v p => (h.2.2.2 v p.1).imp_left (⟨·, k o.2 p.2⟩)⟩

theorem image_le : φ.image X ≤ Y := let ⟨_, _, _, _, h⟩ := h; image_le_iff.2 fun v p => mem_preimage.2 (h.2.1 v p)

theorem error : rk X + rk Y - 2 * rk (φ.image X) ≤ 2 * ε := by
  have l := h.image_le
  obtain ⟨A, B, a, b, h⟩ := h
  have p : rk A ≤ rk (φ.image X) := (rk_mono fun v p => mem_image.2 ⟨_, mem_image.2 ⟨v, h.1 p, rfl⟩, (h.2.2.1 v p).2⟩).trans (Lin.Map.rk_image_le ..)
  have q : exc Y (φ.image X) ≤ exc Y B := excess_mono₃ le_rfl fun v p => mem_image.2 ⟨_, (h.2.2.2 v p).imp_left (h.1 ·)⟩
  linarith [excess_of_le₂ l, excess_of_le₂ h.1]

end Close

section
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] [Finite ι] {A : Nets κ n} {S : ι → A.Parts} {σ τ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] [∀ a, Finite (τ a)]
  {R : Lifting.Rep K A.degrees σ} {R' : Lifting.Rep K A.degrees τ} {X : ∀ a, K.Sub (σ a)} {Y : ∀ a, K.Sub (τ a)}

variable (R X) in
def Nears (N : Piece K S) (t : Finset (κ → ℕ)) (ε : ℝ) : Prop := ∃ φ : ∀ a, K.Map (N.σ a) (σ a), N.R.Commutes R φ N.V ∧ (∀ a, (φ a).image (N.V a) ≤ X a) ∧
  ∀ a ∈ t, rk (N.V a) + rk (X a) - 2 * rk ((φ a).image (N.V a)) ≤ ε

variable (S R R' X Y) in
def Alike : Prop := ∀ t, ∀ ε > 0, ∃ N : Piece K S, Nears R X N t ε ∧ Nears R' Y N t ε

theorem Alike.symm (h : Alike S R R' X Y) : Alike S R' R Y X := fun t ε p => (h t ε p).imp fun _ => And.symm

theorem Alike.rk_le (h : Alike S R R' X Y) (a) : rk (X a) ≤ rk (Y a) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨N, ⟨φ, -, -, x⟩, ψ, -, l, y⟩ := h {a} _ (half_pos p)
  have : rk ((φ a).image (N.V a)) ≤ rk (N.V a) := Lin.Map.rk_image_le ..
  linarith [x a (by simp), y a (by simp), rk_mono (l a)]

theorem Alike.stable (h : Alike S R R' X Y) : R'.Stable Y := by
  have k {a Z} (l : ∀ (N : Piece K S) φ, N.R.Commutes R' φ N.V → (∀ a, (φ a).image (N.V a) ≤ Y a) → ∀ v ∈ N.V a, φ a v ∈ Z) : Y a ≤ Z :=
    excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| le_of_forall_pos_le_add fun ε p => by
      obtain ⟨N, -, φ, c, m, e⟩ := h {a} ε p
      have x : rk ((φ a).image (N.V a)) ≤ rk (N.V a) := Lin.Map.rk_image_le ..
      have y : exc (Y a) Z ≤ exc (Y a) ((φ a).image (N.V a)) := excess_mono₃ le_rfl (image_le_iff.2 fun v p => mem_preimage.2 (l N φ c m v p))
      linarith [e a (by simp), excess_of_le₂ (m a)]
  exact Rep.stable_iff.2 ⟨fun a b t x => image_le_iff.2 (k fun N φ c m v p => mem_preimage.2 (c x p ▸ m b (mem_image.2
    ⟨_, (Rep.stable_iff.1 N.stable).1 a b t x (mem_image.2 ⟨v, p, rfl⟩), rfl⟩))), fun a => k fun N φ c _ v p => by
      have : N.R.act a a 1 v = v := by simpa [sub_eq_zero] using (Rep.stable_iff.1 N.stable).2 a p
      simp [← c (A.degrees.one_mem a) p, this]⟩

theorem tends_alike {X : I → ∀ a, K.Sub (σ a)} {Y : I → ∀ a, K.Sub (τ a)} (h : ∀ i, Alike S R R' (X i) (Y i)) (r : R.IsAdic S) (r' : R'.IsAdic S) {ν W}
    {Φ : Nets.Functional S ν W} (long : Φ.IsLong) (k : Piece.Tends Φ l (fun i => ⟨r, (h i).symm.stable⟩) x) : Piece.Tends Φ l (fun i => ⟨r', (h i).stable⟩) x := by
  choose N a b using fun p : I × Finset (κ → ℕ) × ℕ => h p.1 p.2.1 (1 / (p.2.2 + 1)) (by positivity)
  have like {M : I → Piece K S} (h : ∀ p, Nears (M p.1).R (M p.1).V (N p) p.2.1 (1 / (p.2.2 + 1))) : Piece.Like (l ×ˢ atTop ×ˢ atTop) (fun _ => 1) N (M ·.1) := by
    choose φ c m le using h
    refine Piece.like_of_hom (fun p => ⟨φ p, c p, m p⟩) fun a => (Asymptotics.isLittleO_one_iff ℝ).2 <| squeeze_zero' (.of_forall fun p => ?_)
      ((((eventually_ge_atTop {a}).prod_inl _).prod_inr _).mono fun p m => le p a (m (by simp))) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd.snd)
    have : rk ((φ p a).image ((N p).V a)) ≤ rk ((N p).V a) := Lin.Map.rk_image_le ..
    dsimp only [Piece.Hom.error]; linarith [rk_mono (m p a)]
  replace like := (@like (fun i => ⟨r', (h i).stable⟩) b).symm.trans (@like (fun i => ⟨r, (h i).symm.stable⟩) a)
  have down {f : I → ℝ} {x} : Tendsto (fun p : I × Finset (κ → ℕ) × ℕ => f p.1) (l ×ˢ atTop ×ˢ atTop) x ↔ Tendsto f l x := by
    conv_rhs => rw [← map_fst_prod l ((atTop : Filter (Finset (κ → ℕ))) ×ˢ (atTop : Filter ℕ))]
    rfl
  exact ⟨fun W => down.1 (by simpa using ((Asymptotics.isLittleO_one_iff ℝ).1 (like.defect W)).add (down.2 (k.1 W))), down.1 (by
    simpa using ((Asymptotics.isLittleO_one_iff ℝ).1 (like.number (F := fun _ => Φ) (fun W => (Asymptotics.isLittleO_one_iff ℝ).2 (down.2 (k.1 W))) fun _ => long)).add
      (down.2 k.2))⟩

end
end SteinbergForms.Lifting.Field
