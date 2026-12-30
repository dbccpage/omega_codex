import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.WideLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.DefectConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.JoiningModule

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Matrix Summit.Model Summit.Model.Over
open RamanujanBound (GrMod)
open Weak (Rows terms ample Degrees)
open Products.Rough (ex dm Finite' HasLengths ex_mono ex_of_le ex_triangle ex_nonneg)
open Robustness.Values (Space fwd bwd mem_fwd mem_relationPreimage_iff ex_fwd_le excess_relationPreimage_le push grow grow_img regroupRingHom Linked)
open Diagonal.SheafComparison (ex_image)

variable {P K L V W : Type} [Divisors P] [OpField K] [OpField L] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {G : Degrees H} {n : Deg H → ℕ} {a b h : Deg H} {η : ℝ}

local notation "𝐡" => Tests.Space.polar H

structure Tight (Ω : Submodule Kᵐᵒᵖ (V × W)) (T : Submodule Kᵐᵒᵖ W) (η : ℝ) : Prop where
  total : ex ⊤ (bwd Ω ⊤) ≤ η
  onto : ex T (fwd Ω ⊤) ≤ η
  injective : dm (bwd Ω ⊥) ≤ η
  size : dm T ≤ dm (⊤ : Submodule Kᵐᵒᵖ V) + η

theorem dim_relation_eq_add [Finite' K V] [Finite' K W] (Ω : Submodule Kᵐᵒᵖ (V × W)) : dm Ω = dm (fwd Ω ⊤) + dm (bwd Ω ⊥) := by
  rw [show fwd Ω ⊤ = Ω.map (.snd ..) by ext; simp [mem_fwd], Products.Rough.dim_map_eq_sub_dim_inf_ker, ← Products.Rough.length_map_of_injective (LinearMap.inl_injective (M₂ := W)) (bwd Ω ⊥),
    show (bwd Ω ⊥).map (.inl _ _ W) = Ω ⊓ (LinearMap.snd ..).ker by ext ⟨x, y⟩; simp [mem_relationPreimage_iff]; grind, sub_add_cancel]

theorem closure_maps {f : V →ₗ[Kᵐᵒᵖ] W} {U T} (l : U ≤ Submodule.comap f T) : Rk.closure U ≤ (Rk.closure T).comap f := Submodule.map_le_iff_le_comap.1 <|
  Rk.le_closure_iff.2 <| nonpos_iff_eq_zero.1 <| by grw [Rk.map_left, Rk.anti_right l, Rk.le_closure_iff.1 le_rfl]

theorem relImage_relPreimage_le₂ (Ω : Submodule Kᵐᵒᵖ (V × W)) {T} (l : fwd Ω ⊥ ≤ T) : fwd Ω (bwd Ω T) ≤ T := fun x m => by
  obtain ⟨v, m, r⟩ := mem_fwd.1 m; obtain ⟨y, m, s⟩ := mem_relationPreimage_iff.1 m
  exact (Submodule.sub_mem_iff_left _ m).1 (l (mem_fwd.2 ⟨v - v, sub_self v, Ω.sub_mem r s⟩))

theorem dim_submodule_prod [Finite' K V] [Finite' K W] (U : Submodule Kᵐᵒᵖ V) (T : Submodule Kᵐᵒᵖ W) : dm (U.prod T) = dm U + dm T :=
  (congrArg ENNReal.toReal (by rw [← Submodule.prod_bot, Rk.prod])).trans (ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _))

def comp {U : Type} [AddCommGroup U] [Module Kᵐᵒᵖ U] (A : Submodule Kᵐᵒᵖ (U × V)) (B : Submodule Kᵐᵒᵖ (U × W)) : Submodule Kᵐᵒᵖ (V × W) :=
  ⟨⟨⟨{p | ∃ u, (u, p.1) ∈ A ∧ (u, p.2) ∈ B}, fun ⟨_, a, b⟩ ⟨_, c, e⟩ => ⟨_, A.add_mem a c, B.add_mem b e⟩⟩, 0, A.zero_mem, B.zero_mem⟩, fun r _ ⟨_, a, b⟩ => ⟨_, A.smul_mem r a, B.smul_mem r b⟩⟩

theorem dim_le_excess_add_dim [Finite' K V] (U T : Submodule Kᵐᵒᵖ V) : dm U ≤ ex U T + dm T := ex_triangle ..

section

variable {U : Type} [AddCommGroup U] [Module Kᵐᵒᵖ U] {S : Submodule Kᵐᵒᵖ V} (R : Submodule Kᵐᵒᵖ (V × U)) (ρ : Submodule Kᵐᵒᵖ (U × W))

variable (S) in
@[irreducible] def through : Submodule Kᵐᵒᵖ ((V ⧸ S) × W) := comp (R.map ((LinearMap.snd ..).prod (S.mkQ ∘ₗ .fst ..))) ρ

variable {R ρ} in
theorem mem_through {w y} : (w, y) ∈ through S R ρ ↔ ∃ v x, S.mkQ v = w ∧ (v, x) ∈ R ∧ (x, y) ∈ ρ := by
  unfold through; constructor
  · rintro ⟨_, ⟨⟨v, x⟩, r, ⟨⟩⟩, i⟩; exact ⟨v, x, rfl, r, i⟩
  · rintro ⟨v, x, rfl, r, i⟩; exact ⟨x, ⟨_, r, rfl⟩, i⟩

theorem tight_comp [Finite' K U] [Finite' K V] [Finite' K W] {A B T δ} (top : bwd R A = ⊤) (bot : bwd R B = S) (single : fwd R ⊥ ≤ B) (onto : ex A (fwd R ⊤) ≤ η)
    (fills : ex T (fwd ρ A) ≤ δ - η) (total : ex A (bwd ρ ⊤) ≤ δ) (ker : ex (bwd ρ ⊥) B ≤ δ) (size : dm T + η ≤ ex A B + δ) : Tight (through S R ρ) T δ := by
  have all : ⊤ = Submodule.map S.mkQ ⊤ := by simp
  have quot {U} : dm (Submodule.map S.mkQ U) = ex U S := by rw [dm, Products.Rough.ex_map, Submodule.comap_bot, Submodule.ker_mkQ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [all, Products.Rough.ex_map]
    refine (ex_mono top.ge (A' := bwd R (bwd ρ ⊤)) fun v m => ?_).trans (excess_relationPreimage_le.trans total)
    exact let ⟨x, m, r⟩ := mem_relationPreimage_iff.1 m; let ⟨y, _, m⟩ := mem_relationPreimage_iff.1 m; mem_relationPreimage_iff.2 ⟨y, trivial, mem_through.2 ⟨v, x, rfl, r, m⟩⟩
  · refine (ex_mono le_rfl (A' := fwd ρ (fwd R ⊤)) fun y m => ?_).trans (((ex_triangle ..).trans (add_le_add fills (ex_fwd_le.trans onto))).trans_eq (sub_add_cancel ..))
    exact let ⟨x, i, m⟩ := mem_fwd.1 m; let ⟨v, _, r⟩ := mem_fwd.1 i; mem_fwd.2 ⟨_, trivial, mem_through.2 ⟨v, x, rfl, r, m⟩⟩
  · refine (ex_mono (U' := (bwd R (bwd ρ ⊥)).map S.mkQ) (fun _ m => ?_) le_rfl).trans (quot.trans_le (bot ▸ excess_relationPreimage_le.trans ker))
    obtain ⟨y, e, m⟩ := mem_relationPreimage_iff.1 m; obtain ⟨v, x, rfl, r, i⟩ := mem_through.1 m; exact ⟨v, mem_relationPreimage_iff.2 ⟨x, mem_relationPreimage_iff.2 ⟨y, e, i⟩, r⟩, rfl⟩
  have : ex (fwd R ⊤) B ≤ ex ⊤ S := bot ▸ (ex_mono le_rfl (relImage_relPreimage_le₂ R single)).trans (ex_fwd_le (Z := R))
  rw [all, quot]; linarith [ex_triangle A (fwd R ⊤) B]

end

theorem exists_kernel {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {n'} {A : Rows K (ample H) n Y.all.sec} {N : Rows K (ample H) n' Y.all.sec} (Z : Robustness.Values.Rel M A)
    (Z' : Robustness.Values.Rel M N) : ∃ U, A.Keeps U ∧ ∀ a, ample H a → U a = fwd (Z.row a) (bwd (Z'.row a) ⊥) := by
  classical
  refine ⟨fun a => if ample H a then fwd (Z.row a) (bwd (Z'.row a) ⊥) else ⊥, ⟨fun {a x} _ m => ?_, fun {a b s x} _ _ o m => ?_⟩, fun _ g => by simp [g]⟩ <;> split_ifs at m with p
  · exact Z.one (mem_fwd.1 m).choose_spec.2
  · simp [show x = 0 from m]
  · split_ifs with q; swap; simp [A.off _ (q ·.2)]
    obtain ⟨v, m, r⟩ := mem_fwd.1 m; obtain ⟨y, e, m⟩ := mem_relationPreimage_iff.1 m
    exact mem_fwd.2 ⟨_, mem_relationPreimage_iff.2 ⟨_, by simp [show y = 0 from e], Z'.mem p q o m⟩, Z.mem p q o r⟩
  · simp [show x = 0 from m]

@[simps] def pull {S S' : Type} [Ring S] [Ring S'] {sec : (P → ℝ) → AddSubgroup S} (R : Rows K G n sec) (F : Tests.Filtration (convex P) d S') (f : S' →+* S)
    (mem : ∀ ⦃D s⦄, s ∈ F.sec D → f s ∈ sec D) : Rows K G n F.sec :=
  ⟨fun a b s => R.act a b (f s), fun m k => by rw [map_add, R.add (mem m) (mem k)], fun g m k => by rw [_root_.map_mul, R.mul g (mem m) (mem k)], fun _ => R.off _, F.one_mem_sub⟩

theorem move_mem (J) ⦃D s⦄ (m : s ∈ Y.all.sec D) : (moveHom J).compLeft ℕ s ∈ Y.all.sec D :=
  let ⟨g, e⟩ := Variety.exists_move_on J (Set.countable_range s); Set.mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)

noncomputable abbrev moved (J : Site ↪ Site) (R : Rows K G n Y.all.sec) := pull R Y.all _ (move_mem J)

theorem move_mk (J) (x : ℕ → K) : QuaternionForms.move J (UltraPower.mk late x) = .mk late (QuaternionForms.move J <| x ·) :=
  (map_move J (UltraPower.mk late) (fun _ _ => (UltraPower.smul_mk ..).symm) x).symm.trans (congrArg _ (funext fun n => map_move J (· n) (fun _ _ => rfl) x))

@[simp] theorem dim_moved (J) (R : Rows K G n Y.all.sec) : (moved J R).dim a = R.dim a := congrArg (Mx.rk <| R.act a a ·) (map_one _)

theorem Stiff.moved {R : Rows K G n Y.all.sec} (h : Stiff R) (J) : Stiff (moved J R) := by
  have ker {a v r} (k : R.Kernels a v r) : (StrongRankDescent.moved J R).Kernels a v r := fun s m u => (dim_moved J R).trans_le (k _ (move_mem J m) (u.map _))
  refine ⟨fun a c => ?_, fun g p => (h.upper g p).mono fun _ k => ⟨by simpa using k.1, ker k.2⟩, fun g p => (h.lower g p).mono fun _ k => ⟨by simpa using k.1, ker k.2⟩⟩
  have := h.const a (QuaternionForms.move J <| c ·)
  rw [← move_mk] at this
  rwa [dim_moved, ← norm_hom (moveHom J), pull_act, show (moveHom J).compLeft ℕ (Y.const c) = Y.const (QuaternionForms.move J <| c ·) from funext fun n => (map_move J (emb _ _) (map_smul _) (c n)).symm]

variable {𝕋 : Summit.Near.EvenSiteBaseChange Y} [big : Fact (X.IsBig H)]

theorem exists_values (A : Space H 𝕋) {ι : Type} [Countable ι] (U : ι → A.Fam) (a : ι → Deg H) : ∃ (J : _) (χ : 𝕋.base.flat.C →+* 𝕋.base.flat.C),
    Termwise χ (moved J A.R) A.wide ∧ ∀ i, A.cl (U i) (a i) = grow (χ.comp (Robustness.Values.steady 𝕋)) (A.plus (U i) (a i)) := by
  choose W eq using fun n => Mx.exists_eq_img (Space.fg_plus (U := U n) (a := a n))
  choose T c l using fun n i j => exists_lies (W n i j)
  obtain ⟨J, ψ, on, off⟩ := Diagonal.SheafComparison.exists_moves (Set.countable_iUnion fun n => Set.countable_iUnion fun i => Set.countable_iUnion (c n i))
  refine ⟨J, regroupRingHom.comp (moveHom ψ), fun a b t m => (Robustness.Compare.wide_seq A m).trans (Matrix.ext fun i j => congrArg regroupRingHom ?_), fun n => ?_⟩
  · change mk₃ _ = QuaternionForms.move ψ (mk₃ _)
    rw [show ∀ x : _ → 𝕋.base.C, QuaternionForms.move ψ (mk₃ x) = mk₃ (QuaternionForms.move ψ <| x ·) by simp only [mk₃_apply, mk₂_apply, move_mk, implies_true]]
    refine congrArg _ (funext fun q => ?_)
    obtain ⟨T, c, l⟩ := exists_lies (t q)
    obtain ⟨γ, e⟩ := Site.exists_extend c J.injective.injOn
    beta_reduce
    rw [pull_act, show (moveHom J).compLeft ℕ (t q) = γ • t q from funext fun n => (map_move J (fun s : Y.Ring => s n) (fun _ _ => rfl) _).symm.trans (congrFun (move_eq J l e) n), A.smul γ (m q)]
    refine (Robustness.Values.move_smul_eq (A.lies (m q) l i j) ?_).symm
    rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩)
    exacts [by simpa using off (TestsBoundedBy.odd t) (by simp), by simpa [e t m] using on t]
  rw [Space.cl, eq, grow_img, grow_img]
  refine congrArg _ (Matrix.ext fun i j => congrArg regroupRingHom ?_)
  have : QuaternionForms.move ψ (W n i j) = od (W n i j) := by
    simpa using! Robustness.Values.move_smul_eq (g := 1) (l n i j) fun t m => off t (.inl (Set.mem_iUnion_of_mem n (Set.mem_iUnion₂_of_mem j m)))
  change mk₃ (fun _ => od (W n i j)) = QuaternionForms.move ψ (mk₃ fun _ => W n i j)
  simp only [mk₃_apply, mk₂_apply, move_mk, this]

theorem Termwise.one {χ} {R : Rows K G n Y.all.sec} {W : Rows L G n Y.wideSec} {J} (h : Termwise χ (moved J R) W) (l : a.1 ≤ b.1) :
    W.act a b 1 = (R.act a b 1).map (χ.comp (mk₃.comp (Pi.constRingHom ..))) := by
  simpa using! h (a := a) (b := b) (t := 1) fun _ => Y.all.one (sub_nonneg.2 l)

set_option maxHeartbeats 800000 in
theorem exists_wider {n' χ J} {A : Rows K (ample H) n Y.all.sec} {N : Rows K (ample H) n' Y.all.sec} {A' : Rows L _ _ _} {N'} (sa : Stiff A) (sn : Stiff N) (ta : Termwise χ (moved J A) A')
    (tn : Termwise χ (moved J N) N') (ρ : ∀ a, Submodule Kᵐᵒᵖ ((Fin (n a) → K) × (Fin (n' a) → K)))
    (keeps : ∀ ⦃a b : Deg H⦄ ⦃s⦄, ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → ρ a ≤ (ρ b).comap ((Mx.lin (A.act a b s)).prodMap (Mx.lin (N.act a b s)))) :
    letI φ := χ.comp (mk₃.comp (Pi.constRingHom _ K))
    ∃ Z : ∀ a, Submodule Lᵐᵒᵖ _, (∀ a, ∀ v ∈ Z a, N'.act a a 1 *ᵥ v.2 = v.2) ∧
      (∀ ⦃a b : Deg H⦄ ⦃s⦄, ample H b → s ∈ Y.wideSec ↑(b - a) → ∀ v ∈ Z a, (A'.act a b s *ᵥ Prod.fst v, N'.act a b s *ᵥ v.2) ∈ Z b) ∧ ∀ ⦃a⦄, ample H a →
      (∀ x y, A.act a a 1 *ᵥ x = x → N.act a a 1 *ᵥ y = y → (∀ θ > (0 : ℝ), (A.act a _ 1 *ᵥ x, N.act a _ 1 *ᵥ y) ∈ Rk.closure (ρ (a + θ • 𝐡))) → (push φ x, push φ y) ∈ Z a) ∧
      ∀ r, (∀ᶠ θ : ℝ in 𝓝[>] 0, dm (ρ (a + θ • 𝐡)) ≤ r) → dm (Z a) ≤ r := by
  let φ := χ.comp (mk₃.comp (Pi.constRingHom _ K))
  let f (a) : (Fin (n a) → K) × (Fin (n' a) → K) →ₛₗ[φ.op] _ × _ :=
    ⟨.prodMap (push φ).toAddHom (push φ).toAddHom, fun _ _ => Prod.ext ((push φ).map_smulₛₗ ..) ((push φ).map_smulₛₗ ..)⟩
  let op a b s := (Mx.lin (A'.act a b s)).prodMap (Mx.lin (N'.act a b s))
  obtain ⟨Z, stable, rest⟩ := exists_hull (Y := Y) big.out op (fun _ _ _ _ _ g m k v => by simp [op, A'.mul g m k, N'.mul g m k]) (fun a => .span _ (f a '' Rk.closure (ρ a)))
    fun a b t p q m => by
      refine (Submodule.span_le (p := Submodule.comap (op a b (Y.seq t)) (.span _ (f b '' Rk.closure (ρ b))))).2 ?_
      rintro _ ⟨v, i, rfl⟩
      obtain ⟨k, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (saturated_iff_fg.1 (Rk.closed_closure (ρ b)))
      choose c sum using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (e.ge (closure_maps (keeps p q (move_mem J (m j))) i))
      have lim {α β : Type} [Fintype β] (T : _ → Matrix α β K) v (g : Fin k → α → K) (e : ∀ j, ∑ l, c j l • g l = T j *ᵥ v) :
          (limitMatrix T).map χ *ᵥ push φ v = ∑ l, MulOpposite.op (χ (mk₃ (c · l |>.unop))) • push φ (g l) := funext fun i => by
        simpa [mulVec, dotProduct] using! congrArg (χ <| mk₃ ·) (show ∑ x, (T · i x) * Pi.constRingHom _ K (v x) = ∑ l, Pi.constRingHom _ K (g l i) * (c · l |>.unop) from
          funext fun j => by simpa [mulVec, dotProduct] using (congrFun (e j) i).symm)
      suffices eq : op a b (Y.seq t) (f a v) = ∑ l, MulOpposite.op (χ (mk₃ (c · l |>.unop))) • f b (g l) from Submodule.mem_comap.2 <| eq ▸
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g l, e.le (Submodule.subset_span ⟨l, rfl⟩), rfl⟩)
      refine Prod.ext ?_ ?_
      · exact (congrArg (· *ᵥ _) (ta m)).trans ((lim _ v.1 (g · |>.1) fun j => Prod.fst_sum.symm.trans (congrArg Prod.fst (sum j))).trans (by rw [Prod.fst_sum]; rfl))
      · exact (congrArg (· *ᵥ _) (tn m)).trans ((lim _ v.2 (g · |>.2) fun j => Prod.snd_sum.symm.trans (congrArg Prod.snd (sum j))).trans (by rw [Prod.snd_sum]; rfl))
  refine ⟨fun a => Z a ⊓ (Mx.img (A'.act a a 1)).prod (Mx.img (N'.act a a 1)), fun a v ⟨_, _, w, e⟩ => by simp [← e, N'.mul_one (N'.one a)], fun a b s g m v i => ⟨stable g m v i.1,
    ⟨A'.act a b s *ᵥ v.1, by simp [A'.one_mul m]⟩, N'.act a b s *ᵥ v.2, by simp [N'.one_mul m]⟩, fun a g => ⟨fun x y p q i => ⟨(rest g).1 _ fun θ z => Submodule.subset_span ⟨_, i θ z, ?_⟩,
    ⟨push φ x, ?_⟩, push φ y, ?_⟩, fun r small => le_of_forall_pos_le_add fun ε p => ?_⟩⟩
  · have l : a.1 ≤ (a + θ • 𝐡).1 := le_add_of_nonneg_right (big.out.smul z).nonneg
    simp only [op, ta.one l, tn.one l]; exact Prod.ext (Robustness.Values.push_mulVec φ _ x) (Robustness.Values.push_mulVec φ _ y)
  · rw [ta.one le_rfl]; exact (Robustness.Values.push_mulVec ..).symm.trans (congrArg _ p)
  · rw [tn.one le_rfl]; exact (Robustness.Values.push_mulVec ..).symm.trans (congrArg _ q)
  obtain ⟨θ, ⟨⟨-, ka⟩, -, kn⟩, small, z⟩ := ((((sa.moved J).upper g (half_pos p)).and ((sn.moved J).upper g (half_pos p))).and (small.and self_mem_nhdsWithin)).exists
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ((ex_nonneg ..).trans small) p.le) (Rk.le_of_fg fun S l fg => (ENNReal.ofReal_toReal (Rk.ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal ?_))
  obtain ⟨σ, m, u, into⟩ := (rest g).2 S (l.trans inf_le_left) fg θ z
  have key {n} {A : Rows K (ample H) n Y.all.sec} {A' : Rows L _ _ _} (s : Stiff A) (t : Termwise χ (moved J A) A') (k : (moved J A).Kernels a (θ • 𝐡) (ε / 2)) :
      dm (Mx.img (A'.act a a 1) ⊓ (Mx.lin (A'.act a (a + θ • 𝐡) (Y.seq σ))).ker) ≤ ε / 2 := by
    have e := Products.Rough.dim_map_eq_sub_dim_inf_ker (Mx.lin (A'.act a (a + θ • 𝐡) (Y.seq σ))) (Mx.img (A'.act a a 1))
    rw [← Mx.img_mul, A'.mul_one (by rw [add_sub_cancel_left]; exact seq_wide big.out m (big.out.smul z).1), Robustness.Values.dim_img_eq_rank, Robustness.Values.dim_img_eq_rank, t fun q => mem_step (m q) a, t.one le_rfl,
      Weak.Action.rk_map, Weak.Action.rk_map, ← Rows.dim, ← dim_moved J] at e
    rw [t fun q => mem_step (m q) a, t.one le_rfl]
    exact (sub_eq_of_eq_add' (eq_add_of_sub_eq e.symm)).ge.trans (sub_le_iff_le_add'.2 ((s.moved J).le_lim k (big.out.smul z).1 m u))
  have x := (ex_image (f _) (Rk.closure (ρ _)) (U' := ⊥) (Z' := ⊥) (Submodule.map_le_iff_le_comap.2 into) bot_le).trans ((congrArg ENNReal.toReal (Rk.closure_left ..)).trans_le small)
  have y := (dim_submodule_prod _ _).trans_le (add_le_add (key sa ta ka) (key sn tn kn))
  replace y : dm (S ⊓ (op a (a + θ • 𝐡) (Y.seq σ)).ker) ≤ _ :=
    y.trans' (ex_mono (fun v i => ⟨⟨(l i.1).2.1, congrArg Prod.fst i.2⟩, (l i.1).2.2, congrArg Prod.snd i.2⟩) le_rfl)
  change dm S ≤ _
  linarith only [x, y, Products.Rough.dim_map_eq_sub_dim_inf_ker (op a (a + θ • 𝐡) (Y.seq σ)) S]

set_option maxHeartbeats 400000 in
theorem ex_plus_le {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {A : Space H 𝕋} (Z : Robustness.Values.Rel M A.R) (g : ample H a) (g' : ample H b) (am : ample H (b - a))
    {x : Fin (d + 1) → Y.Ring} (deg : ∀ j, x j ∈ Y.all.sec ↑(b - a)) (socle : dm (⨅ j, (M.act a b (Y.all.of (b - a) (x j))).hom.ker) ≤ η)
    (old : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj b)) ≤ ex (Z.image ⊤ b) (Z.image ⊥ b) + η) (new : ex (A.plus (Z.image ⊤) a) (A.plus (Z.image ⊥) a) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) + η)
    (dom : ex ⊤ (bwd (Z.row a) ⊤) ≤ η) {T : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} (large : ex ⊤ T ≤ η) : ex (A.plus (Z.image ⊤) a) (A.plus (Z.image ⊥) a ⊔ fwd (Z.row a) T) ≤ (d + 5) * η := by
  have ker : dm (bwd (Z.row b) (Z.image ⊥ b)) ≤ η := by
    have : ex (Z.image ⊤ b) (Z.image ⊥ b) ≤ ex ⊤ (bwd (Z.row b) (Z.image ⊥ b)) := (ex_mono le_rfl (relImage_relPreimage_le₂ (Z.row b) (T := Z.image ⊥ b) le_rfl)).trans (ex_fwd_le (Z := Z.row b))
    rw [ex_of_le le_top] at this; linarith only [this, old]
  set B := bwd (Z.row a) (A.plus (Z.image ⊥) a)
  have each j : ex B (M.act a b (Y.all.of (b - a) (x j))).hom.ker ≤ η := by
    refine (Products.Rough.ex_map _ B ⊥).ge.trans ((dim_le_excess_add_dim _ _).trans ((add_le_add ((ex_mono (U' := bwd (Z.row b) _) ?_ le_rfl).trans (excess_relationPreimage_le.trans_eq
      (congrArg ENNReal.toReal (Space.plus_mem (Z.keeps ⊥) g am (deg j))))) ker).trans_eq (zero_add η)))
    rintro _ ⟨v, m, rfl⟩; exact let ⟨y, m, r⟩ := mem_relationPreimage_iff.1 m; mem_relationPreimage_iff.2 ⟨_, ⟨y, m, rfl⟩, Z.mem g g' (deg j) r⟩
  have small := (dim_le_excess_add_dim B _).trans (add_le_add ((Products.Rough.ex_iInf_le ..).trans (Finset.sum_le_sum fun j _ => each j)) socle)
  have x : ex (bwd (Z.row a) ⊤ ⊓ T) B ≤ ex (A.plus (Z.image ⊥) a ⊔ fwd (Z.row a) T) (A.plus (Z.image ⊥) a) := 
    (ex_mono (U := bwd (Z.row a) ⊤ ⊓ T) (U' := bwd (Z.row a) (A.plus (Z.image ⊥) a ⊔ fwd (Z.row a) T)) (fun v m =>
    (mem_relationPreimage_iff.1 m.1).elim fun y r => mem_relationPreimage_iff.2 ⟨y, Submodule.mem_sup_right (mem_fwd.2 ⟨v, m.2, r.2⟩), r.2⟩) le_rfl).trans excess_relationPreimage_le
  have y : ex (bwd (Z.row a) ⊤) (bwd (Z.row a) ⊤ ⊓ T) ≤ η := (congrArg ENNReal.toReal (Rk.self_inf ..)).trans_le ((ex_mono le_top le_rfl).trans large)
  have mono {a T} : fwd (Z.row a) T ≤ Z.image ⊤ a := fun _ m => mem_fwd.2 ((mem_fwd.1 m).imp fun _ k => ⟨trivial, k.2⟩)
  have le : A.plus (Z.image ⊥) a ≤ A.plus (Z.image ⊤) a := iInf_mono fun _ => inf_le_inf_left _ (Submodule.comap_mono (Rk.closure_mono mono))
  rw [ex_of_le le] at new; rw [ex_of_le (le_sup_left (b := fwd (Z.row a) T))] at x
  rw [ex_of_le (sup_le le (mono.trans (Space.le_plus (Z.keeps ⊤) (Weak.isConvex_of_ample g))))]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_succ] at small
  linarith only [x, y, new, dom, small, dim_le_excess_add_dim ⊤ (bwd (Z.row a) ⊤), dim_le_excess_add_dim (bwd (Z.row a) ⊤) (bwd (Z.row a) ⊤ ⊓ T), dim_le_excess_add_dim (bwd (Z.row a) ⊤ ⊓ T) B]

variable (𝕋 a b) in
def ActsAsWideSection (s : 𝕋.base.flat.Ring) (w : Y.flat.Fn) : Prop := s ∈ 𝕋.base.flat.all.sec ↑(b - a) ∧ w ∈ Y.wideSec ↑(b - a) ∧ ∀ A : Space H 𝕋, A.rows.act a b s = A.wide.act a b w

structure Tied (F : 𝕋.base.flat.Mod H) (N : Rows 𝕋.base.flat.C (ample H) n Y.wideSec) where
  row (a : Deg H) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (F.obj a × (Fin (n a) → 𝕋.base.flat.C))
  one {a : Deg H} {v y} : (v, y) ∈ row a → N.act a a 1 *ᵥ y = y
  mem {a b : Deg H} {s w v y} : ample H a → ample H b → ActsAsWideSection a b 𝕋 s w → (v, y) ∈ row a → (Over.mul F a b s v, N.act a b w *ᵥ y) ∈ row b

set_option maxHeartbeats 800000 in
theorem exists_tied {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {F : 𝕋.base.flat.Mod H} [HasLengths F] {S : Products.GradedSubmodules F} {k} (link : Linked h (k + 1) η M S)
    (am : Transport.IsAmple (Y.all.rich H) h) {N : Rows 𝕋.base.C (ample H) n Y.all.sec} (stiff : Stiff N) (Z' : Robustness.Values.Rel M N) {x : Fin (d + 1) → Y.Ring} (deg : ∀ j, x j ∈ Y.all.sec h)
    (near : ∀ i ∈ Set.Icc 1 (k + 1), Tight (Z'.row (i • h)) (Mx.img (N.act (i • h) _ 1)) η ∧ dm (⨅ j, (M.act (i • h) ((i + 1) • h) (Y.all.of h (x j))).hom.ker) ≤ η) :
    ∃ (J χ N' : _) (Ω : Tied (Products.GradedSubmodules.quot S) N'), Termwise χ (moved J N) N' ∧
      ∀ i ∈ Set.Icc 1 k, Tight (Ω.row (i • h)) (Mx.img (N'.act (i • h) _ 1)) (2 * (d + 2) ^ (k + 1) * η + (d + 5) * η) := by
  obtain ⟨A, Z, R, tie⟩ := link
  obtain ⟨J, χ, ta, cl⟩ := exists_values A (ι := Bool × ℕ) (fun q => bif q.1 then Z.image ⊤ else Z.image ⊥) (·.2 • h)
  obtain ⟨N', tn⟩ := (stiff.moved J).exists_wide big.out χ
  obtain ⟨ρ, one, stable, rest⟩ := exists_wider (stiff_action A.toAction) stiff ta tn (fun a => comp (Z.row a) (Z'.row a)) fun a b s p q m _ ⟨_, u, v⟩ => ⟨_, Z.mem p q m u, Z'.mem p q m v⟩
  simp only [← Robustness.Values.steady.eq_1] at rest
  have unit a := tn.one (le_refl (a : Deg H).1)
  rw [← Robustness.Values.steady] at unit
  generalize χ.comp (Robustness.Values.steady 𝕋) = φ at cl rest unit
  let Ω a := through (S.1 a) (R.row a) (ρ a)
  refine ⟨J, χ, N', ⟨Ω, fun m => (mem_through.1 m).elim fun _ k => k.elim fun _ k => one _ _ k.2.2, ?_⟩, tn, fun i ⟨low, high⟩ => ?_⟩
  · exact fun {a b s w _ y} p q t m => (mem_through.1 m).elim fun v k => k.elim fun x k => mem_through.2
      ⟨_, _, congrArg (Over.mul (Products.GradedSubmodules.quot S) a b s) k.1, R.mem p q t.1 k.2.1, (t.2.2 A).symm ▸ stable q t.2.1 _ k.2.2⟩
  change Tight (through (S.1 (i • h)) (R.row (i • h)) (ρ (i • h))) _ _
  have g := Robustness.Values.ample_nsmul am low; have g' := Robustness.Values.ample_nsmul am i.succ_pos
  have cv := Weak.isConvex_of_ample g
  have now : i ∈ Set.Icc 1 (k + 1) := ⟨low, high.trans k.le_succ⟩
  have next : i + 1 ∈ Set.Icc 1 (k + 1) := ⟨i.succ_pos, Nat.succ_le_succ high⟩
  have old := (tie i now).old; have new := (tie i now).new; have top := (tie i now).top; have bot := (tie i now).bot; have single := (tie i now).single; have onto := (tie i now).onto
  have sub := (tie i now).sub; have t := (near i now).1; have socle := (near i now).2; have old' := (tie _ next).old; have t' := (near _ next).1
  obtain ⟨U, keeps, eq⟩ := exists_kernel Z Z'
  replace sub := (sub (k := i + 1) keeps ⟨i.lt_succ_self, next.2⟩).trans (mul_le_mul_of_nonneg_left (add_le_add_left ((congrArg (ex · _) (eq _ g')).trans_le ((ex_fwd_le (Z := Z.row _)).trans t'.injective)) η) (by clear * -; positivity))
  obtain ⟨mem, short⟩ := rest g
  have cl₁ := cl (true, i); have cl₀ := cl (false, i); have step : (i + 1) • h - i • h = h := by module
  dsimp only [cond] at cl₀ cl₁
  clear tie near cl rest t'
  generalize (i + 1) • h = b at *; generalize i • h = a at *
  have η0 := (ex_nonneg ..).trans onto
  have both {v x y} (p : (v, x) ∈ Z.row a) (q : (v, y) ∈ Z'.row a) : (push φ x, push φ y) ∈ ρ a := mem x y (Z.one p) (Z'.one q) fun θ z =>
    have m := mem_step (Y.all.one (big.out.smul z).nonneg) a (u := θ • 𝐡); Rk.le_closure _ ⟨_, Z.mem g ((ample H).up g z) m p, Z'.mem g ((ample H).up g z) m q⟩
  have left {x} (p : x ∈ A.plus (Z.image ⊥) a) : (push φ x, 0) ∈ ρ a := (push φ).map_zero ▸ mem x 0 ((Space.keeps_plus (Z.keeps ⊥)).one cv p) (by simp) fun θ z => by
    let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩
    rw [mulVec_zero]
    exact closure_maps (f := .inl _ _ (Fin (n (a + θ • 𝐡)) → 𝕋.base.C)) (U := Z.image ⊥ _) (T := comp (Z.row _) (Z'.row _))
      (fun x m => let ⟨v, e, r⟩ := mem_fwd.1 m; ⟨v, r, (show v = 0 from e) ▸ Submodule.zero_mem _⟩)
      (Weak.Action.plus_le (A := A.toAction) (Z.keeps ⊥) big.out cv z rfl p)
  have dom : ex ⊤ (bwd (Z.row a) ⊤) ≤ η := by
    have : ex (Z.image ⊤ a) (Z.image ⊥ a) ≤ dm (bwd (Z.row a) ⊤) :=
      (ex_mono (U' := fwd _ (bwd (Z.row a) ⊤)) (fun x m => mem_fwd.2 ((mem_fwd.1 m).imp fun _ r => ⟨mem_relationPreimage_iff.2 ⟨x, trivial, r.2⟩, r.2⟩)) le_rfl).trans ex_fwd_le
    rw [ex_of_le le_top]; linarith only [this, old]
  have fills : ex (Mx.img (N'.act a a 1)) (fwd (ρ a) (A.cl (Z.image ⊤) a)) ≤ η + η :=
    (ex_image (push φ) _ (Z' := fwd (ρ a) (A.cl (Z.image ⊤) a)) (U' := fwd (Z'.row a) (bwd (Z.row a) ⊤)) (by rw [unit, ← grow_img]; rfl) fun y m => let ⟨v, m, q⟩ := mem_fwd.1 m; let ⟨x, _, p⟩ := mem_relationPreimage_iff.1 m
      mem_fwd.2 ⟨_, cl₁.ge (Submodule.subset_span ⟨x, Space.le_plus (Z.keeps ⊤) cv (mem_fwd.2 ⟨v, trivial, p⟩), rfl⟩), both p q⟩).trans
      ((ex_triangle ..).trans (add_le_add t.onto (ex_fwd_le.trans dom)))
  have len : dm (Mx.img (N'.act a a 1)) = dm (Mx.img (N.act a a 1)) := by rw [unit, Robustness.Values.dim_img_eq_rank, Robustness.Values.dim_img_eq_rank, Weak.Action.rk_map]
  have total : ex (A.cl (Z.image ⊤) a) (bwd (ρ a) ⊤) ≤ (d + 5) * η := by
    refine (ex_image (push φ) _ (Z' := bwd (ρ a) ⊤) (U' := A.plus (Z.image ⊥) a ⊔ fwd (Z.row a) (bwd (Z'.row a) ⊤)) cl₁.le (sup_le (fun x m => mem_relationPreimage_iff.2 ⟨_, trivial, left m⟩) fun x m =>
      let ⟨v, m, p⟩ := mem_fwd.1 m; let ⟨_, _, q⟩ := mem_relationPreimage_iff.1 m; mem_relationPreimage_iff.2 ⟨_, trivial, both p q⟩)).trans ?_
    rw [Space.cl, Space.cl, Robustness.Values.ex_grow _ Space.fg_plus Space.fg_plus] at new
    exact ex_plus_le Z g g' (step ▸ Robustness.Values.ample_of am) (step ▸ deg) (step ▸ socle) old' (sub_le_iff_le_add'.1 (le_of_abs_le new)) dom t.total
  replace short : dm (ρ a) ≤ dm (Mx.img (N.act a a 1)) + dm (A.cl U a) := le_of_forall_pos_le_add fun ε p => short _ <| by
    let _ : Consts Y.C 𝕋.base.C := ⟨𝕋.change.j⟩
    filter_upwards [stiff.upper g (div_pos p four_pos), Weak.Action.eventually_plus (A := A.toAction) keeps big.out g cv (div_pos p four_pos), self_mem_nhdsWithin] with θ ⟨u, _⟩ v z
    have up := (ample H).up g z
    have x := ex_mono (U := fwd (comp (Z.row _) (Z'.row (a + θ • 𝐡))) ⊤) (U' := Mx.img (N.act (a + θ • 𝐡) _ 1)) (fun y m => let ⟨_, _, _, _, r⟩ := mem_fwd.1 m; ⟨y, Z'.one r⟩) (le_refl ⊥)
    have y := ex_mono (U := bwd (comp (Z.row _) (Z'.row (a + θ • 𝐡))) ⊥) (fun x m => let ⟨y, e, v, p, q⟩ := mem_relationPreimage_iff.1 m
      Space.le_plus keeps (Weak.isConvex_of_ample up) ((eq _ up).ge (mem_fwd.2 ⟨v, mem_relationPreimage_iff.2 ⟨y, e, q⟩, p⟩))) (le_refl ⊥)
    replace y := y.trans ((dim_le_excess_add_dim _ _).trans (add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) v) ((Products.Rough.dim_map_eq_sub_dim_inf_ker _ (A.plus U a)).trans_le (sub_le_self _ (ex_nonneg ..)))))
    replace x : _ ≤ N.dim _ := x.trans_eq (Robustness.Values.dim_img_eq_rank _)
    rw [dim_relation_eq_add, Space.cl, Robustness.Values.dim_grow_of_fg _ Space.fg_plus, Robustness.Values.dim_img_eq_rank, ← Rows.dim]; linarith only [x, y, u]
  have ker : ex (bwd (ρ a) ⊥) (A.cl (Z.image ⊥) a) ≤ (d + 2) ^ (k + 1) * (η + η) + (η + η) := by
    rw [ex_of_le (cl₀.trans_le (Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => mem_relationPreimage_iff.2 ⟨0, rfl, left m⟩)))]
    linarith only [dim_relation_eq_add (ρ a), short, sub, len, dim_le_excess_add_dim (A.cl U a) (A.cl (Z.image ⊥) a), fills, dim_le_excess_add_dim (Mx.img (N'.act a a 1)) (fwd (ρ a) (A.cl (Z.image ⊤) a)),
      ex_mono (U := fwd (ρ a) (A.cl (Z.image ⊤) a)) (U' := fwd (ρ a) ⊤) (fun _ m => mem_fwd.2 ((mem_fwd.1 m).imp fun _ k => ⟨trivial, k.2⟩)) (le_refl ⊥)]
  have p₁ : 0 ≤ (d + 2 : ℝ) ^ (k + 1) * η := mul_nonneg (by clear * -; positivity) η0
  have p₂ := mul_nonneg d.cast_nonneg η0
  exact tight_comp (R.row a) (ρ a) top bot single onto (fills.trans (by linarith only [p₁, p₂, η0])) (total.trans (by linarith only [p₁])) (ker.trans (by linarith only [p₂, η0]))
    (by linarith only [len, t.size, neg_le_of_abs_le new, p₁, p₂, η0])

end FormsAsCovers.Summit.Prime.StrongRankDescent
