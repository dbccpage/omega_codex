import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SpecialFibre

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Generic (gap koszul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₀ K₁ : Type} [OpField K₀] [OpField K₁] [Limit.Divisors P] {d N W : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {a : Deg H}

section
variable {𝓡 : Subring K₀} {n : Deg H → ℕ} {S : Strong.Acts 𝓡 𝕐 n} {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} (J : Strong.Chart S 𝓡.subtype V) {e : K₁ →+* K₀}

theorem exists_val (C : Weak.Cone K₁ 𝕐 n) (q : Cvx a.1) {x} : (∃ v, C.val q v = x) ↔ C.act a a 1 *ᵥ x = x :=
  ⟨fun ⟨v, e⟩ => e ▸ (C.val_step q q (𝕐.all.one_mem_sub a) v).symm.trans (Weak.Cone.val_eq ..), fun e => (C.range_val q).ge ⟨x, e⟩⟩

theorem mem_coneBase {C : Weak.Cone K₁ 𝕐 n} (eq) (q : Cvx a.1) {X : Generic.Part C.module} {T : Matrix Unit (Fin (n a)) K₁} (row : ∀ v, v ∈ X.row a ↔ T *ᵥ C.val q v = 0) (v) :
    v ∈ ((coneBase (S := S) C e @eq).up J X).row a ↔ T.map e *ᵥ J.ι q v = 0 := by
  have one : C.act a a 1 * C.act a a 1 = C.act a a 1 := by rw [C.mul q q q (𝕐.all.one_mem_sub a) (𝕐.all.one_mem_sub a), _root_.mul_one]
  have fix : (C.act a a 1).map e *ᵥ J.ι q v = J.ι q v := by
    rw [eq q q (𝕐.all.one_mem_sub a)]; simpa using (J.comm q q (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) v).symm
  refine (Strong.Base.mem_up _ _ q v).trans ((fixed_map (E := ((coneBase (S := S) C e @eq).I.proj splits_top X q).map (Subring.subtype ⊤)) (T := T * C.act a a 1) e
    ⟨by rw [← Matrix.map_mul, (Strong.Chart.proj_spec ..).1], one, by rw [Matrix.mul_assoc, one]⟩
    (proj_iff (fun _ _ _ => rfl) splits_top q fun v => by rw [row, ← mulVec_mulVec, (exists_val C q).1 ⟨v, rfl⟩]) fix).trans ?_)
  rw [Matrix.map_mul, ← mulVec_mulVec, fix]

end

variable {B : Ground} {ν : Type} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {deg : ν → Deg H} (F : Q.Folding deg) (p : Q.Poles h)
  (π : R.Map Q) [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {o : Deg H} {cv : Cvx o.1} {T U : Set Site} {Λ : SheafLayout (B.rows ∪ T) U (R.twist cv)} {φ : K₁ →ₒ Op A.L}
  (δ : Descent (R.twist cv) Λ.J φ.toRingHom) {z : Op A.L}

variable (h) in
abbrev freshOf (Λ : SheafLayout T U R) : Fresh (R.acts h Λ.J) := Λ.toFresh h fun p q k => congrFun₂ (R.gives h Λ.J p q k)

variable (z) in
def low : Generic.Part δ.C.module := δ.part fun b => F.zeros p T π z (b + o)

variable (T z) in
structure Cuts : Prop where
  out : B.rows ⊆ Tᶜ
  lies : Lies (B.rows ∪ T) z
  keeps : ∀ x ∈ F.ops p, Lies Tᶜ x → ∃ y, z * x = y * z

variable {F p π} (k : F.Cuts p T z) (site : Q.site = R.site)
include site

theorem site_out (Λ : SheafLayout (B.rows ∪ T) U (R.twist cv)) (t) : Q.site (Λ.J t) ∉ T := fun n => (Λ.off _).1 (.inr (Λ.site t ▸ site ▸ n))

include k

theorem mem_low (q : Cvx a.1) {v} : v ∈ (F.low p π δ z).row a ↔ φ ∘ δ.C.val q v ∈ F.zeros p T π z (a + o) := by
  refine δ.mem_part (Z := fun b => F.zeros p T π z (b + o)) (fun {a b s} i v l => mem_zeros.2 fun G m => ?_) q
  have j := Joins.twist (a := a) (b := b) (s := (moveHom Λ.J <| s ·)) ⟨i.1, i.2, (Inner.move_mem Λ.J <| i.3 ·)⟩ cv
  have off : Lies (.range Λ.J) fun q => (moveHom Λ.J : 𝕐.Ring →+* _) (s q) := lies_pi.2 fun q => (lies_move Λ.J (Nominal.lies (s q))).mono (Set.image_subset_range ..)
  exact (smul_mul_app_mulVec_act j G v).trans (mem_zeros.1 l _ (mul_act_mem_probes j ((Q.lies j off).mono
    (Set.union_subset k.out (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact site_out site Λ t))) m))

omit site in
theorem keeps_low {Φ : Pole 𝕐.all H} (pole : p.Mem Φ.g Φ.y) : δ.ρ.Keeps Φ (F.low p π δ z) := δ.keeps_part fun b w v q l => mem_zeros.2 fun G m => by
  have n := Inner.Poles.pow pole w
  obtain ⟨G, new, rfl⟩ := add_right_comm b o (w • Φ.g) ▸ fractionRow_div k.out n m
  exact (smul_mul_app_mulVec_act (Joins.twist (Poles.joins n q) cv) ..).symm.trans (mem_zeros.1 l G new)

omit k site in
theorem low_mono : F.low p π δ 1 ≤ F.low p π δ z := fun _ => iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => Submodule.comap_mono fun v l q => mem_zeros.2 fun G m => by
  have := mem_zeros.1 (l q) G m
  rw [one_smul] at this; rw [Matrix.smul_mul, smul_eq_diagonal_mul, ← mulVec_mulVec, this, mulVec_zero]

theorem rowOf_low (q : Cvx a.1) {x} : x ∈ rowOf (F.low p π δ z) q ↔ φ ∘ x ∈ rowOf (F.generic p T π cv Λ.J z) q := by
  have key : (∃ v, δ.C.val q v = x) ↔ ∃ v, ((R.twist cv).nearCone Λ.J).val q v = φ ∘ x := by
    rw [exists_val, exists_val, ← δ.eq q q (𝕐.all.one_mem_sub a), ← φ.injective.comp_left.eq_iff]; exact Eq.congr_left (funext (φ.toRingHom.map_mulVec _ _))
  have mem {v} := mem_generic (F := F) (p := p) (π := π) (cv := cv) (z := z) (v := v) k.out (site_out site Λ) q
  constructor <;> rintro ⟨v, m, e⟩
  · obtain ⟨w, f⟩ := key.1 ⟨v, e⟩; exact ⟨w, mem.2 (by rw [f, ← e]; exact (mem_low δ k site q).1 m), f⟩
  · obtain ⟨w, f⟩ := key.2 ⟨v, e⟩; exact ⟨w, (mem_low δ k site q).2 (by rw [f, ← e]; exact mem.1 m), f⟩

set_option maxHeartbeats 800000 in
theorem isFixed_low : (freshOf h Λ).IsFixed ((R.twist cv).farChart h Λ.J) ((δ.base h).up ((R.twist cv).farChart h Λ.J) (F.low p π δ z)) := fun {a} q n M kill v m => by
  let ι := A.ι.toRingHom.comp φ.toRingHom
  obtain ⟨E, idem, img, mem⟩ : ∃ E : Matrix _ _ K₁, E * E = E ∧ Mx.img E = Rk.closure (rowOf (F.low p π δ z) q) ∧ ∀ v, v ∈ ((δ.base h).up ((R.twist cv).farChart h Λ.J) (F.low p π δ z)).row a ↔
      E.map ι *ᵥ ((R.twist cv).farCone Λ.J).val q v = ((R.twist cv).farCone Λ.J).val q v :=
    ⟨_, Matrix.map_mul.symm.trans (congrArg (Matrix.map · _) (splits_top _).choose_spec.1), (splits_top _).choose_spec.2, Strong.Base.mem_up _ _ q⟩
  obtain ⟨V, count, on⟩ := exists_lies fun i j => E i j
  obtain ⟨γ, eq⟩ := Site.exists_extend (count.union Λ.few.1) Λ.fresh.injective.injOn
  have le : Mx.img E ≤ (Mx.lin (1 - γ • E)).ker := img.trans_le <| (Rk.closure_mono fun v m => by
    obtain ⟨w, e⟩ := img.ge (Rk.le_closure _ ((rowOf_low (x := γ⁻¹ • v) δ k site q).2 ((congrArg (· ∈ rowOf (F.generic p T π cv Λ.J z) q)
      (show φ ∘ (γ⁻¹ • v) = γ⁻¹ • φ ∘ v from funext fun _ => _root_.map_smul φ ..)).mpr
      (generic_smul k.out (site_out site Λ) k.lies (fun t n => (eq t (.inr n)).trans (Λ.exists_fresh.choose_spec.1 t n)) q ((rowOf_low δ k site q).1 m)))))
    have : E *ᵥ γ⁻¹ • v = γ⁻¹ • v := by rw [← e, Mx.lin_apply, mulVec_mulVec, idem]
    rw [LinearMap.mem_ker, Mx.lin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => by simpa [mulVec, dotProduct, smul_sum] using congrArg (γ • · i) this.symm).trans (show Saturated (Mx.lin (1 - γ • E)).ker from saturated_bot.comap _).closure_eq.le
  replace le : γ • E * E = E := ext_iff_mulVec.2 fun v => Eq.symm (by simpa [sub_mulVec, sub_mul, sub_eq_zero] using le ⟨v, rfl⟩)
  have zero : M * E.map ι = 0 := ext_iff_mulVec.2 fun v => by
    obtain ⟨D, e⟩ := Mx.img_le_img.1 (img.trans_le ((Rk.closure_mono (LinearMap.map_le_range.trans (Weak.Cone.range_val _ q).le)).trans (saturated_iff_fg.2 (Mx.fg_img _)).closure_eq.le))
    obtain ⟨w, val⟩ := (((R.twist cv).farCone Λ.J).range_val q).ge (show E.map ι *ᵥ v ∈ _ from ⟨D.map ι *ᵥ v, by
      rw [e, Matrix.map_mul, ← mulVec_mulVec]; exact congrArg (Matrix.map · A.ι *ᵥ _) (δ.eq q q (𝕐.all.one_mem_sub a)).symm⟩)
    rw [zero_mulVec, ← mulVec_mulVec, ← val]; exact kill w ((mem w).2 (by rw [val, mulVec_mulVec, ← Matrix.map_mul, idem]))
  refine (congrArg _ ((mem v).1 m).symm).trans ?_
  rw [mulVec_mulVec, ← le, Matrix.map_mul, ← Matrix.mul_assoc, show (γ • E).map ι = (E.map ι).map (freshOf h Λ).e from Matrix.ext fun i j =>
    ((congrArg A.ι (_root_.map_smul φ ..)).trans (_root_.map_smul A.ι ..)).trans
      (move_eq Λ.fresh (A.ι.lies_iff.2 (φ.lies_iff.2 (((on.apply i).apply j).mono Set.subset_union_left))) eq).symm, ← Matrix.map_mul, zero]; simp

theorem mem_up_low {M : Matrix Unit (Fin (R.n (a + o))) (Op A.L)} (entries : ∀ r c, M r c ∈ Set.range φ) (iff : ∀ v, v ∈ F.zeros p T π z (a + o) ↔ M *ᵥ v = 0) (q : Cvx a.1) (v) :
    v ∈ ((δ.base h).up ((R.twist cv).farChart h Λ.J) (F.low p π δ z)).row a ↔ M.map A.ι *ᵥ ((R.twist cv).farChart h Λ.J).ι q v = 0 := by
  obtain ⟨M, rfl⟩ : ∃ D : Matrix _ _ K₁, D.map φ = M := by choose D e using entries; exact ⟨D, Matrix.ext e⟩
  refine mem_coneBase (C := δ.C) (a := a) (e := A.ι.toRingHom.comp φ.toRingHom) (X := F.low p π δ z) (T := M) ((R.twist cv).farChart h Λ.J) _ q (fun v => ?_) v
  rw [mem_low δ k site q, iff, ← φ.injective.comp_left.eq_iff (a := M *ᵥ _)]; exact Eq.congr (funext (φ.toRingHom.map_mulVec _ _)).symm (by simp)

end FormsAsCovers.Summit.Prime.Inner.Folding
