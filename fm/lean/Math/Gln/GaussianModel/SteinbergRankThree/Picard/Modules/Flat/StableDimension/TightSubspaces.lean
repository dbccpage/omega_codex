import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.DimensionLemmas
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Negligible

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {ι β α : Type} [Finite ι] [Finite β] [Fintype α] {κ ω : ℕ → ℝ}
  {N A M M' S T : ℕ → Ω.Sub ι} {P B K D : ℕ → Ω.Sub β} {Y : ℕ → Sys Ω} {f : ℕ → Ω.Map ι β}

variable (V) in
structure Inside (S N : ℕ → Ω.Sub ι) : Prop where
  const (n) : V.const (S n)
  le (n) : S n ≤ N n

variable (V) in
structure Carries (f : ℕ → Ω.Map ι β) (N A : ℕ → Ω.Sub ι) (P B : ℕ → Ω.Sub β) : Prop where
  const (n) : V.const.toClass.HasMap (f n)
  source (n) : (f n).image (N n) ≤ P n
  kernel (n) : (f n).image (A n) ≤ B n

namespace Inside

theorem bot : Inside V ⊥ N := ⟨fun _ => Class.bot _, fun _ => bot_le⟩

variable (s : Inside V S N)
include s

theorem trans (l : N ≤ T) : Inside V S T := ⟨s.const, fun n => (s.le n).trans (l n)⟩

theorem sup (t : Inside V T N) : Inside V (S ⊔ T) N := ⟨fun n => Class.sup _ (s.const n) (t.const n), fun n => sup_le (s.le n) (t.le n)⟩

theorem inf (t : ∀ n, V.const (T n)) : Inside V (S ⊓ T) N := ⟨fun n => Class.inf _ (s.const n) (t n), fun n => inf_le_left.trans (s.le n)⟩

theorem prod (d : Inside V D P) : Inside V (fun n => (S n).prod (D n)) fun n => (N n).prod (P n) :=
  ⟨fun n => Class.prod _ (s.const n) (d.const n), fun n => Lin.Sub.prod_mono (s.le n) (d.le n)⟩

theorem image (c : Carries V f N A P B) : Inside V (fun n => (f n).image (S n)) P :=
  ⟨fun n => (c.const n).image (s.const n), fun n => ((f n).image_mono (s.le n)).trans (c.source n)⟩

end Inside

theorem Inside.pi {S N : α → ℕ → Ω.Sub ι} (s : ∀ a, Inside V (S a) (N a)) : Inside V (fun n => .pi (S · n)) fun n => .pi (N · n) :=
  ⟨fun n => Class.pi _ fun a => (s a).const n, fun n => Lin.Sub.pi_mono fun a => (s a).le n⟩

theorem Carries.fst : Carries V (fun _ => .ofMat .fst) (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) N A := ⟨by simp, by simp, by simp⟩

theorem Carries.snd : Carries V (fun _ => .ofMat .snd) (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) P B := ⟨by simp, by simp, by simp⟩

theorem Carries.graph (c : Carries V f N A P B) : Carries V (fun n => .pair 1 (f n)) N A (fun n => (N n).prod (P n)) fun n => (A n).prod (B n) :=
  have h {f : Ω.Map ι β} {N P} (l : f.image N ≤ P) : (Lin.Map.pair 1 f).image N ≤ N.prod P :=
    Lin.Map.image_le_iff.2 fun x m => by simpa [m] using Lin.Map.image_le_iff.1 l m
  ⟨fun n => .pair .one (c.const n), fun n => h (c.source n), fun n => h (c.kernel n)⟩

theorem excess_image_eq₄ (f : Ω.Map ι β) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have a := f.rk_exact X; have b := f.rk_exact (X ⊓ f.preimage Y)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), f.image_inf_preimage] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith

namespace Family

theorem Sized.inside (s : 𝓕.Sized κ N A) : Inside V N N := ⟨s.source, fun _ => le_rfl⟩

variable (𝓕 κ ω N A M) in
structure IsTightRealisation : Prop extends 𝓕.Tempered κ N A where
  weight : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n
  constant (n) : V.const (M n)
  small : 𝓕.Little κ fun n => exc (N n ⊓ M n) (A n)
  exc_le {S : ℕ → Ω.Sub ι} : Inside V S N → 𝓕.Little (ω * κ) fun n => exc (S n) (M n) - 𝓕.dimOf κ S A * (ω n * κ n)

variable [Complete Ω]

namespace Tempered

variable (t : 𝓕.Tempered κ N A)
include t

theorem part (s : Inside V S N) : 𝓕.Tempered κ S A := t.mono s.const s.le

variable (y : 𝓕.Mild Y)
include y

theorem dimOf_small (s : Inside V S N) (z : 𝓕.Little κ fun n => exc (S n) (A n)) : 𝓕.dimOf κ S A Y = 0 := by
  have b := t.part .bot
  have := b.dimOf_chain y (f := fun _ => 1) (fun _ => Class.HasMap.one) t.kernel (by simp)
  simp only [Pi.bot_apply, bot_inf_eq, Lin.Map.image_bot] at this
  rw [← bot_sup_eq S, b.dimOf_sup_null y s.const z]
  exact le_antisymm (by simpa [Pi.bot_def] using this) (b.dimOf_nonneg y.over)

variable (t' : 𝓕.Tempered κ P B) (c : Carries V f N A P B) (s : Inside V S N) (i : Inside V T S)
include t' c s i

theorem dimOf_image_sup_le (d : Inside V D P) : 𝓕.dimOf κ ((fun n => (f n).image (S n)) ⊔ D) B Y + 𝓕.dimOf κ T A Y ≤
    𝓕.dimOf κ S A Y + 𝓕.dimOf κ ((fun n => (f n).image (T n)) ⊔ D) B Y :=
  have w := ((i.trans s.le).image c).sup d
  le_trans (add_le_add_left ((t'.part ((s.image c).sup w)).dimOf_mono y ((s.image c).sup d).const (sup_le_sup_left le_sup_right _)) _) <|
    (t.part s).dimOf_image_sup y (t'.part w) c.const (fun n => ((f n).image_mono inf_le_right).trans (c.kernel n)) i.const i.le fun _ => le_sup_left

theorem dimOf_image_add_le (z : 𝓕.Little κ fun n => exc ((f n).image (T n)) (B n)) :
    𝓕.dimOf κ (fun n => (f n).image (S n)) B Y + 𝓕.dimOf κ T A Y ≤ 𝓕.dimOf κ S A Y := by
  simpa [t'.dimOf_small y ((i.trans s.le).image c) z] using t.dimOf_image_sup_le y t' c s i .bot

end Tempered

theorem Filled.little_dim_sub_excess {N A S : ℕ → Ω.Sub Unit} (h : 𝓕.Filled κ ω N A) (t : 𝓕.Tempered κ N A) (p : ∀ᶠ n in 𝓕.𝒰, 0 < ω n) (s : Inside V S N) :
    𝓕.Little (ω * κ) fun n => (𝓕.dimOf κ N A - 𝓕.dimOf κ S A) * (ω n * κ n) - exc (N n) (S n) := by
  intro ε e
  have lim {S} (s : Inside V S N) : Tendsto (fun n => exc (S n) (A n) / κ n) 𝓕.𝒰 (𝓝 (𝓕.lim fun n => exc (S n) (A n) / κ n)) :=
    let ⟨_, h⟩ := (t.part s).size; 𝓕.tendsto_lim (h.mono fun n h => ⟨div_nonneg (exc_nonneg ..) (t.pos n).le, (div_le_iff₀ (t.pos n)).2 h⟩)
  by_contra k
  replace k : ∀ᶠ n in 𝓕.𝒰, exc (N n) (S n) < (𝓕.dimOf κ N A - 𝓕.dimOf κ S A - ε) * (ω n * κ n) :=
    (Ultrafilter.eventually_not.2 k).mono fun n k => by dsimp at k; linarith
  have c : 0 < 𝓕.dimOf κ N A - 𝓕.dimOf κ S A - ε :=
    let ⟨n, p, k⟩ := (p.and k).exists; pos_of_mul_pos_left ((exc_nonneg ..).trans_lt k) (mul_pos p (t.pos n)).le
  have a := t.dimOf_eq .one; have b := (t.part s).dimOf_eq .one; have l := lim t.inside; have l' := lim s
  generalize (𝓕.lim fun n => exc (N n) (A n) / κ n) = σ at a l
  generalize (𝓕.lim fun n => exc (S n) (A n) / κ n) = τ at b l'
  have pos : 0 < σ := (ge_of_tendsto' l fun n => div_nonneg (exc_nonneg ..) (t.pos n).le).lt_of_ne' fun z => by
    rw [z, zero_mul] at a; linarith [(t.part s).dimOf_nonneg .one]
  obtain h | ⟨q, Y, base, y, late, eq⟩ := h
  · linarith [le_of_tendsto l ((h _ (half_pos pos)).mono fun n => (div_le_iff₀ (t.pos n)).2)]
  have x := t.modest (𝓕.lim_eq l ▸ pos)
  have sh := hasShare_sys (𝓕 := 𝓕) (A := A) (.of_forall fun n => ⟨s.const n, s.le n⟩)
    ((l'.div l pos.ne').congr fun n => div_div_div_cancel_right₀ (t.pos n).ne' ..)
  rw [mul_one] at a b
  set d := 𝓕.dimOf κ N A - 𝓕.dimOf κ S A - ε with hd
  suffices (𝓕.dim fun n => sys (N n) (A n)) ≤ τ / σ * (𝓕.dim fun n => sys (S n) (A n)) + (d + ε / 2) / σ by field_simp at this; linarith
  refine dim_le fun Λ z => ?_
  have := late.hull_le_sub (c := (d + ε / 2) / σ) z ⟨by filter_upwards [sh.sub, eq] with n h e using e.1 ▸ h,
    sh.share.congr' (eq.mono fun n e => by simp only [e.1])⟩ <| by
      filter_upwards [eq, k, p, (l.const_mul ((d + ε / 2) / σ)).eventually_const_lt (u := d) (by field_simp; linarith)] with n e k p l
      rw [← mul_div_assoc, lt_div_iff₀ (t.pos n)] at l
      simp only [← e.1, ← e.2, Sys.size_sys, Sys.rank_sys, ← excess_of_ge₂ (s.le n)]; nlinarith
  rw [hull_congr (eq.mono fun _ e => e.1), ← Pi.mul_def, base.null.mul_hull y z]
  obtain o | o := sh.nonneg.eq_or_lt
  · simpa [← o] using this
  grw [this, (sh.finiteDim x.over o x.finiteDim).hull_le sh.sourced z]

theorem Relations.realm {N A M : ℕ → Ω.Sub Unit} (r : 𝓕.Relations κ ω N A M) (h : 𝓕.Filled κ ω N A) (t : 𝓕.Tempered κ N A)
    (p : ∀ᶠ n in 𝓕.𝒰, 0 < ω n) : 𝓕.IsTightRealisation κ ω N A M := by
  refine ⟨t, p.mono fun n p => mul_pos p (t.pos n), r.const, r.null, fun {S} s => ?_⟩
  have m := t.inside.inf r.const
  refine ((h.little_dim_sub_excess t p (s.sup m)).add r.corank).mono fun n => ?_
  rw [(t.part s).dimOf_sup_null .one m.const r.null, Pi.sup_apply, Pi.inf_apply, sup_comm, exc_sup_eq_sub_of_le (s.le n), excess_inf_right_of_le₂ (s.le n), excess_self_inf₃]
  linarith

theorem _root_.SteinbergRankThree.Hodge.Sheaf.Realised.realm {X : Sheaf V} {M} (r : X.Realised 𝓕 κ ω M) : 𝓕.IsTightRealisation κ ω X.source X.kernel M :=
  r.relations.realm r.filled r.tempered r.pos

variable (𝓕 κ ω N A M) in
def Lowers : Prop := (∀ n, V.const (M n)) ∧
  ∀ S, Inside V S N → 𝓕.Little (ω * κ) fun n => exc (S n) (M n) - (𝓕.dimOf κ S A - 𝓕.dimOf κ (S ⊓ M) A) * (ω n * κ n)

theorem Lowers.inf (h : 𝓕.Lowers κ ω N A M) (k : 𝓕.Lowers κ ω N A M') : 𝓕.Lowers κ ω N A (M ⊓ M') :=
  ⟨fun n => Class.inf _ (h.1 n) (k.1 n), fun S s => ((h.2 S s).add (k.2 _ (s.inf h.1))).mono fun n => by
    simp only [Pi.inf_apply, excess_inf_eq_add₂, inf_assoc]; linarith⟩

theorem Lowers.realm (h : 𝓕.Lowers κ ω N A M) (t : 𝓕.Tempered κ N A) (p : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n)
    (z : 𝓕.Little κ fun n => exc (N n ⊓ M n) (A n)) : 𝓕.IsTightRealisation κ ω N A M :=
  ⟨t, p, h.1, z, fun s => ((h.2 _ s).add (.const p (neg_nonpos.2 ((t.part (s.inf h.1)).dimOf_nonneg .one)))).mono fun n => by dsimp; linarith⟩

namespace IsTightRealisation

theorem lowers (r : 𝓕.IsTightRealisation κ ω P B K) (t : 𝓕.Tempered κ N A) (c : Carries V f N A P B) : 𝓕.Lowers κ ω N A fun n => (f n).preimage (K n) := by
  have m (n) := (c.const n).preimage (r.constant n)
  refine ⟨m, fun S s => ?_⟩
  have := t.dimOf_image_add_le .one r.toTempered c s ⟨(s.inf m).const, fun _ => inf_le_left⟩
    (r.small.mono fun n => by grw [Pi.inf_apply, Lin.Map.image_inf_preimage, (s.image c).le n])
  exact ((r.exc_le (s.image c)).add (.const r.weight (sub_nonpos.2 this))).mono fun n => by rw [excess_image_eq₄]; dsimp; linarith

theorem prod (r : 𝓕.IsTightRealisation κ ω N A M) (r' : 𝓕.IsTightRealisation κ ω P B K) :
    𝓕.IsTightRealisation κ ω (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) fun n => (M n).prod (K n) :=
  have t := r.toTempered.prod r'.toTempered
  Lowers.realm (by convert (r.lowers t .fst).inf (r'.lowers t .snd) using 1; ext; simp) t r.weight
    ((r.small.add r'.small).mono (by simp [← Lin.Sub.prod_inf]))

theorem pi {N A M : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (q : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n) (r : ∀ a, 𝓕.IsTightRealisation κ ω (N a) (A a) (M a)) :
    𝓕.IsTightRealisation κ ω (fun n => .pi (N · n)) (fun n => .pi (A · n)) fun n => .pi (M · n) := by
  have t := Tempered.pi p fun a => (r a).toTempered
  refine Lowers.realm ?_ t q ((Little.sum (s := .univ) (.of_forall p) fun a _ => (r a).small).mono (by simp [← pi_inf]))
  rw [show (fun n => .pi (M · n)) = Finset.univ.inf fun a n => (Lin.Map.ofMat (.pull (a, ·))).preimage (M a n) by ext; simp [Finset.inf_apply]]
  refine Finset.inf_induction (p := (𝓕.Lowers κ ω (fun n => .pi (N · n)) (fun n => .pi (A · n)) ·)) ?_ ?_ ?_
  exacts [⟨fun _ => Class.top _, fun S _ => (Little.const q le_rfl).mono (by simp [exc])⟩, fun _ h _ => h.inf,
    fun a _ => (r a).lowers t ⟨by simp, by simp, by simp⟩]

variable (r : 𝓕.IsTightRealisation κ ω N A M) (s : Inside V S N)
include r s

theorem tendsto (h : 𝓕.Tight κ ω S A M) : Tendsto (fun n => exc (S n) (M n) / (ω n * κ n)) 𝓕.𝒰 (𝓝 (𝓕.dimOf κ S A)) :=
  Little.tendsto r.weight (r.exc_le s) h

theorem tight_sup (t : Inside V T N) (h : 𝓕.Tight κ ω S A M) (k : 𝓕.Tight κ ω T A M) : 𝓕.Tight κ ω (S ⊔ T) A M := by
  have m := r.inside.inf r.constant
  have a := (r.part s).dimOf_submodular .one (r.part (t.sup m))
  rw [← sup_assoc, (r.part (s.sup t)).dimOf_sup_null .one m.const r.small, (r.part t).dimOf_sup_null .one m.const r.small] at a
  refine (((Little.add h k).add (r.exc_le (s.inf (t.sup m).const))).add (.const r.weight (sub_nonpos.2 a))).mono fun n => ?_
  have b := excess_triangle₄ (S n) (S n ⊓ (T n ⊔ N n ⊓ M n)) (M n)
  have c : exc (S n) (T n ⊔ N n ⊓ M n) = exc (S n) (M n ⊔ T n) := by rw [sup_comm, inf_sup_assoc_of_le _ (t.le n), excess_inf_right_of_le₂ (s.le n)]
  rw [excess_self_inf₃] at b; rw [Pi.sup_apply S, excess_sup_eq_add₅]; dsimp; linarith

theorem tight_image (r' : 𝓕.IsTightRealisation κ ω P B K) (c : Carries V f N A P B) (h : 𝓕.Tight κ ω S A M) : 𝓕.Tight κ ω (fun n => (f n).image (S n)) B K := by
  have m := s.inf fun n => (c.const n).preimage (r'.constant n)
  have := r.dimOf_image_add_le .one r'.toTempered c s ⟨m.const, fun _ => inf_le_left⟩
    (r'.small.mono fun n => by grw [Pi.inf_apply, Lin.Map.image_inf_preimage, (s.image c).le n])
  refine ((Little.add h (r.exc_le m)).add (.const r.weight (sub_nonpos.2 this))).mono fun n => ?_
  have := excess_triangle₄ (S n) (S n ⊓ (f n).preimage (K n)) (M n)
  rw [excess_self_inf₃] at this; rw [excess_image_eq₄]; dsimp; linarith

theorem excess_sup_le₄ (t : Inside V T N) (h : 𝓕.Tight κ ω T A M) :
    𝓕.Little (ω * κ) fun n => exc (S n) (T n ⊔ M n) - (𝓕.dimOf κ (S ⊔ T) A - 𝓕.dimOf κ T A) * (ω n * κ n) :=
  ((r.exc_le (s.sup t)).add h).mono fun n => by rw [Pi.sup_apply, excess_sup_eq_add₅, sup_comm (M n)]; linarith

theorem little (t : Inside V T N) (h : 𝓕.Tight κ ω T A M) (l : 𝓕.dimOf κ (S ⊔ T) A ≤ 𝓕.dimOf κ T A) : 𝓕.Little (ω * κ) fun n => exc (S n) (T n ⊔ M n) :=
  ((r.excess_sup_le₄ s t h).add (.const r.weight (sub_nonpos.2 l))).mono (by simp)

end IsTightRealisation

theorem Tight.prod (h : 𝓕.Tight κ ω N A M) (k : 𝓕.Tight κ ω P B K) (t : 𝓕.Tempered κ N A) (t' : 𝓕.Tempered κ P B) :
    𝓕.Tight κ ω (fun n => (N n).prod (P n)) (fun n => (A n).prod (B n)) fun n => (M n).prod (K n) :=
  (Little.add h k).mono fun n => by rw [t.dimOf_prod .one t', excess_prod₂]; linarith

theorem Tight.pi {N A M : α → ℕ → Ω.Sub ι} (p : ∀ n, 0 < κ n) (q : ∀ᶠ n in 𝓕.𝒰, 0 < (ω * κ) n) (h : ∀ a, 𝓕.Tight κ ω (N a) (A a) (M a))
    (t : ∀ a, 𝓕.Tempered κ (N a) (A a)) : 𝓕.Tight κ ω (fun n => .pi (N · n)) (fun n => .pi (A · n)) fun n => .pi (M · n) :=
  have e := tendsto_nhds_unique (((Tempered.pi p t).tendsto_hullOf .one).congr fun Λ => Sized.hullOf_pi .one Λ.cast_nonneg p fun a => (t a).1)
    (tendsto_finsetSum _ fun a _ => (t a).tendsto_hullOf .one)
  (Little.sum (s := .univ) q fun a _ => h a).mono (by simp [e, Finset.sum_mul])

end Family

end SteinbergRankThree.Hodge
