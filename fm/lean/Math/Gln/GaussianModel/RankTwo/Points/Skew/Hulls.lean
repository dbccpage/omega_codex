import Gln.GaussianModel.RankTwo.Points.Skew.GenericFibres

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Equiv Stable

variable {Ω K L : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] [Tensor L] [Complete L] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {α ι : Type}
  [Finite α] [Finite ι]

namespace Skew

def guarded (R : L.Sub (ι ⊕ Unit)) (J : L.Sub Unit) (B : L.Sub ι) : ℝ := exc J (R.relImage B) + rk (R.relImage B) + exc (B.comap .fst) R

@[fun_prop] theorem bdd_guarded {P : Type} (R : L.Sub (ι ⊕ Unit)) (J) (B : P → _) : Bdd fun z => guarded R J (B z) := by unfold guarded; fun_prop

theorem tendsto_guarded (R : ℕ → L.Sub (ι ⊕ Unit)) (J : ℕ → L.Sub Unit) (B : ℕ → L.Sub ι) :
    Tendsto (fun j => guarded (R j) (J j) (B j)) (hyperfilter ℕ) (𝓝 (guarded (ulim (hyperfilter ℕ) R) (ulim _ J) (ulim _ B))) := by
  simpa [guarded, Lin.Sub.relImage] using ((tendsto_exc_ultralimit (hyperfilter ℕ) J fun j => (R j).relImage (B j)).add
    (tendsto_rk_ultralimit _ fun j => (R j).relImage (B j))).add (tendsto_exc_ultralimit _ (fun j => (B j).comap .fst) R)

theorem guarded_red_le (R : K.Sub (ι ⊕ Unit)) (J B A) : guarded (red R) J (red B) ≤ exc J (red A) + dist A (R.relImage B) + guarded R ⊥ B := by
  have a := red.excess_relImage_le_sub B R
  have b := excess_swap₂ ((red R).relImage (red B)) (red (R.relImage B))
  have c := (red.excess_spec_le A (R.relImage B)).trans (excess_le_dist₂ ..)
  rw [red.rk_eq] at b
  rw [guarded, guarded, excess_eq_zero₂.2 bot_le]
  linarith [excess_triangle₄ J (red A) ((red R).relImage (red B)), excess_triangle₄ (red A) (red (R.relImage B)) ((red R).relImage (red B))]

abbrev Vals {f : SitedFieldEmbedding S.const.lin L} (Q : Sample S f) (w : Weight Q.P) (X : (Fun L).Sub ι) (A : Q.P → L.Sub ι) : Prop :=
  Tracks w.ae (fun _ => (Fun.const L).invOn) Q.value (fun m => fnOver S f (S.member m)) A X

theorem tracks_const {f : SitedFieldEmbedding S.const.lin L} (Q : Sample S f) (w : Weight Q.P) (C : L.Sub ι) : Vals Q w (Fun.const L C) fun _ => C := by
  have : Vals Q w (Fun.const L C) _ := Tracks.const ⟨C, trivial, rfl⟩
  simpa using this

theorem tracks_expr {f : SitedFieldEmbedding S.const.lin L} (Q : Sample S f) (w : Weight Q.P) (p : α → Perm Site) (m) {R : Ω.Sub ι} (r : S.const R) :
    Vals Q w (fnEmb S f (blockOf S.member p m)) (fun z => blockOf (Q.value z) p m) ∧ Vals Q w (fnEmb S f R) fun _ => f (S.const.toLin R) := by
  simp only [Lax.map_sigma, SitedFieldEmbedding.map_perm]
  exact ⟨.sigma fun _ => .copy (.gen _) _, by rw [fnEmb_apply, fnOver_const S f r]; exact tracks_const Q w _⟩

theorem mean_guarded {f : SitedFieldEmbedding S.const.lin L} {Q : Sample S f} {w : Weight Q.P} [w.IsMean] (g : Generic f (w.map Q.pt)) (p : α → Perm Site) (m) {R} (r : S.const R) (J) :
    (w fun z => guarded (f (S.const.toLin R)) J (blockOf (Q.value z) p m)) =
      exc (Fun.const L J) (fnEmb S f (R.relImage (blockOf S.member p m))) + guarded R ⊥ (blockOf S.member p m) := by
  have h := Q.generic_iff.1 g
  have ⟨b, r⟩ := tracks_expr Q w p m r
  have i := Tracks.image b r
  refine (w.eq_of_tendsto (((h.tendsto_excess (tracks_const Q w J) i).add (h.tendsto_rk i)).add (h.tendsto_excess (Tracks.comap b .fst) r))).trans ?_
  rw [← Hom.map_relImage, ← Hom.map_comap, (fnEmb S f).rk_eq, (fnEmb S f).excess_hom_eq, guarded, excess_eq_zero₂.2 bot_le, Weight.IsMean.mass_eq]; ring

theorem rawHull_over [IsRich L] (f : SitedFieldEmbedding S.const.lin L) {N : Ω.Sub ι} {Λ} (n : S.const N) (X) (l : 0 ≤ Λ) :
    rawHull (Fun.const L).range Λ (fnOver S f N) (fnOver S f X) = rawHull S.const Λ N X := by
  obtain ⟨A, _, e⟩ := exists_ultralimit_eq (S.toFun X)
  have := S.toSurf.rawHull (N := N) (A := X) n trivial l
  rw [S.surf.const_eq] at this
  refine Eq.trans ?_ this
  change rawHull _ _ _ (Fun.map f (S.toFun X)) = rawHull _ _ (S.toFun N) (S.toFun X)
  rw [fnOver_const S f n, S.toFun_const n, ← e, ← hull_eq_rawHull (share_ultrafilterLimitMean A), ← Weight.hull_emb _ f, hull_eq_rawHull (share_ultrafilterLimitMean _)]; simp

variable {Q : Sample S f} {w : Weight Q.P} [w.IsMean] (c : KeepsConst S f) (h : Q.IsGeneric w)
  (g : ∀ {r : ℕ → ℝ} (t : Tendsto r (hyperfilter ℕ) atTop), Generic (limEmb c t) ((seqs w).map (limit c t Q).pt))
include h g

theorem le_share {r : ℕ → ℝ} (t : Tendsto r (hyperfilter ℕ) atTop) {X : Ω.Sub Unit} {A : ℕ → Q.P → K.Sub Unit}
    (a : ∀ j, (Q.near (r j)).Values w (fnOver S (nearEmb S f (r j)) X) (A j)) (J : ℕ → K.Res.Sub Unit) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ j in hyperfilter ℕ, exc (Fun.const _ (ulim _ J)) (fnOver S (limEmb c t) X) ≤ w.share (fun z => red (A j z)) (J j) + ε := by
  replace e := div_pos e three_pos
  obtain ⟨α, _, p, m, R, k, d⟩ := SubField.exists_expr (S.generate.ge (X := X) trivial) e
  have lim := (Weight.isLimit_ultralimit (hyperfilter ℕ) fun _ => w).tendsto
    (f := fun j z => guarded (red (nearEmb S f (r j) (S.const.toLin R))) (J j) (red (blockOf ((Q.near (r j)).value z) p m)))
    (F := fun z => guarded (limEmb c t (S.const.toLin R)) (ulim _ J) (blockOf ((limit c t Q).value z) p m)) fun z => by
      convert tendsto_guarded _ J _ using 3
      exacts [rfl, by simp [red.map_perm]]
  rw [mean_guarded (Q := limit c t Q) (w := seqs w) (g t) p m k] at lim
  filter_upwards [lim.eventually_const_lt (sub_lt_self _ e)] with j lim
  have h := h.twist (.act S (.of 1 (r j)))
  have ⟨b, v⟩ := tracks_expr (Q.near (r j)) w p m k
  have a := h.mean_dist (a j) (Tracks.image b v)
  rw [← fnEmb_apply, ← Hom.map_relImage, (fnEmb S _).dist_eq] at a
  have := w.mono fun z => guarded_red_le (nearEmb S f (r j) (S.const.toLin R)) (J j) (blockOf ((Q.near (r j)).value z) p m) (A j z)
  rw [w.map_add, w.map_add, a, mean_guarded (Q := Q.near (r j)) (w := w) h.generic p m k, Lax.map_bot, excess_eq_zero₂.2 bot_le] at this
  grw [← fnEmb_apply, excess_triangle₄ _ (fnEmb S _ (R.relImage (blockOf S.member p m))) _, (fnEmb S _).excess_hom_eq, excess_le_dist₂ _ X, dist_comm, Weight.share]
  linarith

theorem keepsShares : Q.KeepsShares w := fun C k X ε e => by
  by_contra! no
  obtain ⟨r, t, no⟩ := exists_seq_forall_of_frequently no
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  choose A a lt using no
  obtain ⟨j, l⟩ := (le_share c h g t a (fun j => red (nearEmb S f (r j) (S.const.toLin C))) e).exists
  rw [← limEmb_apply c t, ← fnOver_const _ _ k, ← fnEmb_apply, ← fnEmb_apply, (fnEmb S _).excess_hom_eq] at l
  linarith [lt j]

theorem keepsHulls : Q.KeepsHulls w := fun Z o Λ l ε e => by
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (mul_pos o.pos e) Λ
  by_contra! no
  obtain ⟨r, t, no⟩ := exists_seq_forall_of_frequently no
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  have (j : ℕ) : ∃ A J, (Q.near (r j)).Values w (fnEmb S (nearEmb S f (r j)) (Z.source ⊓ Z.kernel)) A ∧
      exc (red (nearEmb S f (r j) (S.const.toLin Z.source))) J + Λ * w.share (fun z => red (A z)) J < Z.rank * (Z.hull S.const Λ - ε) := by
    obtain ⟨Y, y, lt⟩ := no j
    rw [sysOver, fnOver_const _ _ o.source] at y
    obtain ⟨A, _, a, rfl⟩ := Sample.evaluates_iff.1 y
    rw [Samp.map_sampled, Samp.hull_sampled _ _ _ l] at lt
    obtain ⟨J, lt⟩ := exists_lt_of_ciInf_lt lt
    rw [Hom.map_inf]; exact ⟨_, J, Tracks.inf ((Q.near _).values_of_const w o.source) a, lt⟩
  choose A J a lt using this
  have := le_of_tendsto (b := Z.rank * (Z.hull S.const Λ - ε)) ((tendsto_exc_ultralimit _ (fun j => red (nearEmb S f (r j) (S.const.toLin Z.source))) J).add_const
    (Λ * (exc (Fun.const _ (ulim _ J)) (fnOver S (limEmb c t) (Z.source ⊓ Z.kernel)) - η))) ((le_share c h g t a J e).mono fun j k => by linear_combination lt j + Λ * k)
  have b := rawHull_le (N := fnOver S (limEmb c t) Z.source) (A := fnOver S (limEmb c t) (Z.source ⊓ Z.kernel)) l
    (show (Fun.const _).range (Fun.const _ (ulim _ J)) from ⟨_, trivial, rfl⟩)
  rw [rawHull_over _ o.source _ l, fnOver_const _ _ o.source, (Fun.const _).excess_hom_eq, unnormalisedHull_inf_kernel o.source l, limEmb_apply] at b
  rw [mul_sub Z.rank, Sys.hull, mul_div_cancel₀ _ o.pos.ne'] at this
  linarith

end Skew

variable {Q : Sample S f} {w γ : Weight Q.P} (h : Q.IsGeneric w) (c : KeepsConst S f) (k : ∀ t ∈ countableTests S, (∀ a, (t.x a).1.isRight) → Q.KeepsTest w t)
include h c k

theorem Sample.IsGeneric.keepsHulls : Q.KeepsHulls w := have := h.isMean; Skew.keepsHulls c h fun t => Skew.generic_limit c t h k

theorem Sample.IsGeneric.keepsHulls_gauss (g : Q.IsGeneric γ) (m : Q.FibreMaximum w γ) : Q.KeepsHulls γ :=
  have := h.isMean; have := g.isMean; Skew.keepsHulls c g fun t => Skew.generic_gauss c t g m (Skew.generic_limit c t h k)

theorem Sample.IsGeneric.keepsShares_gauss (g : Q.IsGeneric γ) (m : Q.FibreMaximum w γ) : Q.KeepsShares γ :=
  have := h.isMean; have := g.isMean; Skew.keepsShares c g fun t => Skew.generic_gauss c t g m (Skew.generic_limit c t h k)

end RankTwoForms.Points
