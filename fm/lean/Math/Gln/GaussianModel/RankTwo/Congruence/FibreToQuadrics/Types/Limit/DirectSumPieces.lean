import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis

noncomputable section
namespace RankTwoForms.Congruence.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Descent Lin.Sub Finset Equiv

variable {K K' : Lin} {α ι : Type} [Fintype α] [Finite ι] {T T' R : Set Site} {p : α → Perm Site} {m : α → Member} {v : Member → K.Sub Unit} {ε : ℝ}

theorem on_productKer [Sited K] (o : ∀ m, On R (v m)) : On (⋃ a, p a '' R) (productKer p m v) :=
  Class.finsetSup _ fun a _ => On.mono (On.image (o _) _) (Set.subset_iUnion (p · '' R) a)

section
variable [Tensor K] (d : Pairwise fun a b => Disjoint (p a '' R) (p b '' R)) (o : ∀ m, On R (v m))
include d o

omit [Fintype α] in
theorem on_rest {s : Finset α} {a} (n : a ∉ s) : On (p a '' R)ᶜ (s.sup fun b => perm (p b) (v (m b))) :=
  Class.finsetSup _ fun _ h => On.compl (On.image (o _) _) (d (ne_of_mem_of_not_mem h n).symm)

theorem point_productKer [Sited K'] (x : Galois.Point K K') (h : ∀ {S} {X Y : K.Sub Unit}, On S X → On Sᶜ Y → x (X ⊔ Y) = x X ⊔ x Y) :
    x (productKer p m v) = productKer p m fun m => x (v m) := by
  unfold productKer
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n ih => rw [sup_cons, sup_cons, h (On.image (o _) _) (on_rest d o n), ih, x.map_perm]

theorem rk_productKer (r : ∀ m, rk (v m) = 1 / 2) : 1 - rk (productKer p m v) = 1 / 2 ^ Fintype.card α := by
  unfold productKer Fintype.card
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n ih => rw [sup_cons, (On.indep (On.image (o _) _) (on_rest d o n) disjoint_compl_right).rk_sup, ih, card_cons, Emb.rk_eq, r]; ring

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

omit [Complete Ω] in
theorem on_eval [Tensor K] (N : Normal S T) (f : SitedFieldEmbedding S.const.lin K) (o : ∀ m, On S.sites (v m)) : On Tᶜ (N.eval f v) :=
  Class.relPreimage _ (f.on N.on_C) (Class.sigma _ fun a => On.compl (On.image (o _) _) (N.off a))

omit [Complete Ω] in
theorem exists_on_eval [Tensor K] (N : Normal S T) : ∃ U : Set Site, U.Countable ∧ ∀ (f : SitedFieldEmbedding S.const.lin K) {v}, (∀ m, On S.sites (v m)) → On U (N.eval f v) :=
  let ⟨_, u, c⟩ := exists_on N.C
  ⟨_, u.union (Set.countable_iUnion fun a => S.countable.image (N.p a)), fun f _ o => Class.relPreimage _ (f.on (On.inl c))
    (Class.sigma _ fun a => On.inr (On.mono (On.image (o _) _) (Set.subset_iUnion (N.p · '' S.sites) a)))⟩

theorem exists_near {A : Ω.Sub Unit} (c : T.Countable) (o : On Tᶜ A) (e : 0 < ε) : ∃ N : Normal S T, dist A N.fn ≤ ε :=
  let ⟨_, _, p, m, E, d, o, h⟩ := exists_normal S c o e; ⟨⟨p, m, E.relSymm, d, Class.relSymm _ o⟩, by simpa [Normal.fn, Normal.eval]⟩

structure Piece (N : Normal S T) (T' : Set Site) (ε : ℝ) where
  {α ι : Type}
  [fintype : Fintype α]
  [finite : Finite ι]
  [nonempty : Nonempty ι]
  p : α → Perm Site
  m : α → Member
  disjoint : Pairwise fun a b => Disjoint (p a '' S.sites) (p b '' S.sites)
  off : Disjoint T' (⋃ a, p a '' S.sites)
  on_eval {K : Lin} [Tensor K] (f : SitedFieldEmbedding S.const.lin K) {v} : (∀ m, On S.sites (v m)) → On (⋃ a, p a '' S.sites)ᶜ (N.eval f v)
  e : Mat Unit ι
  C : S.const.lin.Sub ι
  on_C : On Tᶜ C
  near : dist (N.fn ⊔ productKer p m S.member) ((S.const.incl C ⊔ (productKer p m S.member).pow ι).comap e) ≤ ε * (1 / 2 ^ Fintype.card α)

attribute [instance] Piece.fintype Piece.finite Piece.nonempty

theorem nonempty_piece (N : Normal S T) (c : T'.Countable) (le : T ⊆ T') (e : 0 < ε) : Nonempty (Piece N T' ε) := by
  classical
  have := Fintype.ofFinite N.α
  obtain ⟨U, u, oC⟩ := exists_on N.C
  set V := ⋃ a, N.p a '' S.sites
  obtain ⟨q, cq, fresh⟩ := exists_copies N.α Set.countable_empty S.countable
    ((c.union u).union (Set.countable_iUnion fun a => S.countable.image (N.p a))) disjoint_bot_left
  have d : Pairwise fun a b => Disjoint (q a '' S.sites) (q b '' S.sites) := cq.pairwise
  set R := ⋃ a, q a '' S.sites
  have off : Disjoint (T' ∪ U ∪ V) R := Set.disjoint_iUnion_right.2 fun a => by first | exact fresh a | exact (fresh a).symm
  simp only [Set.disjoint_union_left] at off
  set X := productKer q N.m S.member
  have oX : On R X := on_productKer S.on_member
  have oB {K : Lin} [Tensor K] {v : Member → K.Sub Unit} (o : ∀ m, On S.sites (v m)) a : On Rᶜ (perm (N.p a) (v (N.m a))) :=
    On.compl (On.image (o _) _) (Set.disjoint_iUnion_left.1 off.2 a).symm
  set η := ε * (1 / 2 ^ Fintype.card N.α) / (Fintype.card N.α + 1)
  have swap a : ∃ (D : Ω.Sub Unit) (Θ : _), perm (N.p a) (S.member (N.m a)) ≤ D ∧ D ≤ perm (N.p a) (S.member (N.m a)) ⊔ X ∧ S.const Θ ∧ On Tᶜ Θ ∧
      dist (relImage Θ X) D ≤ η := by
    set Z := (univ.erase a).sup fun b => perm (q b) (S.member (N.m b))
    have oZ : On R Z := Class.finsetSup _ fun a _ => On.mono (On.image (S.on_member _) _) (Set.subset_iUnion (q · '' S.sites) a)
    have x : X = perm (q a) (S.member (N.m a)) ⊔ Z := by rw [← sup_insert (f := fun b => perm (q b) (S.member (N.m b))), insert_erase (mem_univ a)]; rfl
    have mul {g T} (o : On T (perm g (S.member (N.m a)))) (z : On Tᶜ Z) : sys ⊤ (perm g (S.member (N.m a)) ⊔ Z) = sys ⊤ (S.member (N.m a)) * sys ⊤ Z := by
      rw [← sys_perm g ⊤ (S.member _), Lax.map_top, sys_mul (Class.top _) o (Class.top _) z, inf_top_eq]
    obtain ⟨g, fix, h⟩ := exists_perm_of_sys (A := X) (c.mono le) (On.compl oX (off.1.1.mono_left le))
      (Class.sup _ (On.compl (On.image (S.on_member (N.m a)) _) (N.off a)) (On.compl oZ (off.1.1.mono_left le)))
      (by rw [x, mul (On.image (S.on_member _) _) (on_rest d S.on_member (notMem_erase a univ)), mul (oB S.on_member a) (by simpa)])
    obtain ⟨Θ, k, o, -, lt⟩ := S.swaps g T (c.mono le) fix (X := X) trivial η (by positivity)
    refine ⟨_ ⊔ Z, Θ, le_sup_left, sup_le_sup_left (le_sup_right.trans x.ge) _, k, o, le_of_eq_of_le ?_ lt.le⟩
    rw [h]; congr 1; ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]
  choose D Θ lo hi k o near using swap
  let Γ : Ω.Sub (N.α ⊕ Σ _ : N.α, Unit) := inter fun a => (Θ a).comap (.pull (Sum.map (fun _ => a) fun _ => ⟨a, ()⟩))
  have hΓ : Γ.relImage (X.pow _) = .sigma fun a => (Θ a).relImage X := by
    ext; simp only [mem_relImage, Lin.Sub.mem_sigma, Lin.Sub.mem_pow, Γ, Lin.Sub.Rel, Lin.Sub.mem_inter, mem_comap, Mat.pull_app, Classical.skolem]
    exact ⟨fun ⟨x, a, b⟩ => ⟨fun a _ => x a, fun k => ⟨a k, by convert b k using 1; ext (_ | _) <;> rfl⟩⟩,
      fun ⟨x, h⟩ => ⟨(x · ()), fun k => (h k).1, fun k => by convert (h k).2 using 1; ext (_ | _) <;> rfl⟩⟩
  set E := (S.const.incl N.C).relSymm
  have kC : S.const (E.relComp Γ) := Class.relComp _ (Class.relSymm _ (S.const.incl_mem _)) (Class.inter _ fun a => Class.comap _ (k a))
  refine ⟨q, N.m, d, off.1.1, fun f _ o => Class.relPreimage _ (f.on (On.compl oC off.1.2.symm)) (Class.sigma _ (oB o)), .inr, S.const.toLin (E.relComp Γ),
    S.const.toLin.on kC (Class.relComp _ (Class.relSymm _ (S.const.incl.on N.on_C)) (Class.inter _ fun a => Class.comap _ (o a))), ?_⟩
  have h₁ (C : Ω.Sub (N.α ⊕ Unit)) : (C ⊔ X.pow _).comap .inr = C.relImage (X.pow _) ⊔ X := by
    rw [pow_sum, pow_unit]
    ext y; simp only [mem_comap, Lin.Sub.mem_sup, mem_relImage]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      refine ⟨a ∘ .inr, ⟨a ∘ .inl, ?_, by simpa [Lin.Sub.Rel]⟩, b ∘ .inr, (Lin.Sub.mem_prod.1 hb).2, by simpa [funext_iff] using congrArg (· ∘ Sum.inr) h⟩
      rw [show a ∘ .inl = -(b ∘ .inl) from eq_neg_of_add_eq_zero_left (by simpa [funext_iff] using congrArg (· ∘ Sum.inl) h)]; exact neg_mem (Lin.Sub.mem_prod.1 hb).1
    · rintro ⟨a, ⟨x, hx, r⟩, b, hb, rfl⟩
      exact ⟨_, r, Sum.elim (-x) b, Lin.Sub.mem_prod.2 ⟨neg_mem hx, hb⟩, by ext (_ | _) <;> simp⟩
  have h₂ : N.fn ⊔ X = E.relImage (.sigma D) ⊔ X := by
    rw [Normal.fn, Normal.eval, ← relImage_relSymm]
    refine le_antisymm (by unfold blockOf; gcongr; exact lo _) (sup_le ?_ le_sup_right)
    have := (flat_of_tensor X).relImage_sup_le (R := E) (On.indep (Class.sigma _ (oB S.on_member)) oX disjoint_compl_left)
      (On.indep (Class.relSymm _ (S.const.incl.on oC)) oX off.1.2)
    rw [pow_unit, sup_comm X, sup_comm (X.pow _)] at this
    refine le_trans (relImage_mono le_rfl ?_) this
    rw [show X.pow (Σ _ : N.α, Unit) = .sigma fun _ => X by ext; simp [Unique.forall_iff, Sigma.forall], ← sigma_sup]; gcongr; exact hi _
  rw [S.const.incl_toLin kC, h₁, relImage_relComp, hΓ, h₂, dist_comm]
  grw [dist_sup_sup, dist_self, add_zero, dist_relImage, dist_self, zero_add, dist_sigma, sum_le_sum fun a _ => near a]
  simp only [sum_const, card_univ, nsmul_eq_mul, η]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]; gcongr; simp

end RankTwoForms.Congruence.Limit
