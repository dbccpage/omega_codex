import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.SumSurjectsOnQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SubmoduleFromGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.BoundedFieldSections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {J : Site ↪ Site}
open scoped Matrix

local notation "𝐞" => Variety.emb (Up (Model.Over.C Y)) (Up F)
local notation "𝕌" => UltraPower (Prime.Ground.E B) tripleUltrafilter

theorem IsEmbeddedBoundedField.agree {A' : B.Tame tripleUltrafilter} {Φ} {j : Op A'.L →+* Up Γ.E} (field : IsEmbeddedBoundedField Γ N loc A' Φ j) {line} (h : Γ.IsLine (T := T) line)
    {M : Y.Mod H} {L' : Flat fun _ => M} (R : ∀ a : Deg H, IsConvex a.1 → N.Row L' (a + o) (k a)) (deg : ι → Deg H) : Sites.Agree deg R (line.bounded field.within) Γ j Φ :=
  ⟨field.bounds, field.clears, field.comp, fun {a b _} m r c => Set.mem_of_eq_of_mem (congrArg (Prime.Yoneda.up Γ.j) (congrFun₂ (NearSectionPair.sec_eq (R a m.1).1 (R b m.2).1 (m.isFree T o)).symm r c))
    ((field.holds R).mem m ⟨(), r⟩ ⟨(), c⟩), fun e => have m := (Prime.Yoneda.Standard.jets_bounded field.within).1 e.jets; ⟨h.same m.1, m.2.imp fun _ k =>
      (AddMonoidHomClass.isometry_of_norm Φ (norm_hom Φ)).injective ((field.val _).trans (k.trans (field.comp _).symm))⟩⟩

theorem ker_eq_img {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] {m : Matrix β α C₀} {g : Matrix α β C₀} (e : m * g * m = m) : (Mx.lin m).ker = Mx.img (1 - g * m) :=
  le_antisymm (fun v (k : _ *ᵥ v = 0) => ⟨v, show (1 - g * m) *ᵥ v = v by rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, k]; simp⟩) <| by
    rintro _ ⟨w, rfl⟩; exact (Matrix.mulVec_mulVec w m _).trans (by rw [Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp)

theorem mulVec_one {α : Type} (m : Matrix α Unit C₀) (x : Unit → C₀) (r) : (m *ᵥ x) r = m r () * x () := by simp [Matrix.mulVec, dotProduct]

theorem close_kernel {M : Type} [AddCommGroup M] [Module C₀ᵐᵒᵖ M] [Module.Finite C₀ᵐᵒᵖ M] (f : (Unit → C₀) →ₗ[C₀ᵐᵒᵖ] M) {z q : C₀} {ζ} (a : ‖z * q‖ ≤ ζ) (b : 1 - ‖z‖ ≤ ‖q‖ + ζ) :
    Prime.Yoneda.Close (2 * ζ) ((Mx.lin (Matrix.of fun _ _ : Unit => z)).ker.map f) ((Mx.img (Matrix.of fun _ _ : Unit => q)).map f) := by
  have size (x : Matrix Unit Unit C₀) : mass (Mx.img x) = ‖x () ()‖ := (Prime.Yoneda.mass_img x).trans (by
    simpa using (congrArg Mx.rk (show x = .diagonal fun _ => x () () from Matrix.ext fun _ _ => (Matrix.diagonal_apply_eq (fun _ => x () ()) ()).symm)).trans (Mx.rk_diagonal _))
  have first : xs (Mx.img (Matrix.of fun _ _ : Unit => q)) (Mx.lin (Matrix.of fun _ _ : Unit => z)).ker = ‖z * q‖ :=
    (relLength_map_left _ _ ⊥).symm.trans (by rw [← Mx.img_mul]; exact (size _).trans (by simp [Matrix.mul_apply]))
  have second : mass (Mx.img (Matrix.of fun _ _ : Unit => z)) + mass (Mx.lin (Matrix.of fun _ _ : Unit => z)).ker = mass (Mx.img (1 : Matrix Unit Unit C₀)) := by
    rw [show Mx.img (1 : Matrix Unit Unit C₀) = ⊤ from top_unique fun v _ => ⟨v, Matrix.one_mulVec v⟩]
    simpa only [Submodule.map_top, inf_top_eq] using! dim_map_add_dim_ker_inf (Mx.lin (Matrix.of fun _ _ : Unit => z)) ⊤
  simp only [size, Matrix.of_apply, Matrix.one_apply_eq, norm_one] at second
  refine ⟨le_trans (ex_map_le f ..) ((Prime.Ends.relLength_swap ..).trans_le ?_), le_trans (ex_map_le f ..) (first.trans_le (by linarith only [a, norm_nonneg (z * q)]))⟩
  rw [first, size, Matrix.of_apply]; linarith only [a, b, second]

open Summit.Prime Summit.Prime.Inner Summit.Prime.Inner.Folding in
theorem corner_mem {Q : Prime.Inner Y H A} {deg : ι → Deg H} {h} [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (F : Q.Folding deg) (p : Q.Poles h) (i) :
    (F.row i * F.col i) () () ∈ F.ops p :=
  have j : Joins (deg i) (deg i) (1 : ℕ × ℕ × ℕ → Y.Ring) := .one (F.isConvex i); have x := Poles.joins p.one j.1
  .inr ⟨i, i, Q.act _ _ 1, ⟨act_mem j, by rw [Q.mul j j, mul_one], 0, 1, _, p.one, x.mul j, Q.mul j x⟩, by rw [Matrix.mul_assoc, F.one_col]⟩

set_option maxHeartbeats 1600000 in
theorem IsEmbeddedBoundedField.solves {A' : B.Tame tripleUltrafilter} {Φ} {j : Op A'.L →+* Up Γ.E} (field : IsEmbeddedBoundedField Γ N loc A' Φ j) {V M : Y.Mod H} {L₀ : Flat fun _ => V} {L' : Flat fun _ => M}
    {k₀ : Deg H → ℕ} {R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (k₀ a)} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L' (a + o) (k a)} {deg : ι → Deg H}
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (G : (Sites.inner R).Folding deg) {p : (Sites.inner R).Poles N.splits} {π : (Sites.inner R₀).Map (Sites.inner R)} {g : V ⟶ M} (i)
    {Z : Matrix (Fin (k (deg i))) (Fin (k₀ (deg i))) (Up F)} (mat : NearSectionPair.IsMatrix g (R₀ _ (G.isConvex i)).1.1 (R _ (G.isConvex i)).1.1 Z)
    (val : (π.app (deg i)).map A.ι = ((R _ (G.isConvex i)).U.map 𝐞 * Z * (R₀ _ (G.isConvex i)).V.map 𝐞 : Matrix _ (Fin (k₀ (deg i))) _).map N.Φ)
    (consts : ∀ u : _ → B.E, (∀ q, u q ∈ B.consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) {D z q ζ ε δ U} (cuts : G.Cuts p D z) (low : A.ι z ∈ Set.range A'.ι)
    (pin : ‖z * q‖ ≤ ζ ∧ 1 - ‖z‖ ≤ ‖q‖ + ζ) {β : Type} [Fintype β] {y : Matrix _ β (Up Γ.E)}
    (near : Γ.Nears (fun _ : Unit => (R _ (G.isConvex i)).1.1) (Sites.family T L' (deg i) o U) (Mx.img y) ε) (close : Prime.Yoneda.Close δ (Sites.line G i q) (Mx.img (y.map Φ))) :
    Solves Γ L' j (R₀ _ (G.isConvex i)) g (· ∈ G.zeros p D π z (deg i)) U (2 * ζ + δ + ε) := by
  obtain ⟨t, keeps⟩ := cuts.keeps _ (corner_mem G p i) (((FormsAsCovers.Summit.Prime.Inner.lies_mul ((G.lies_row i).mono cuts.out) ((G.lies_col i).mono cuts.out)).apply ()).apply ())
  obtain ⟨row, col, r, c⟩ : ∃ (row : Matrix Unit (Fin (k (deg i))) 𝕌) (col : Matrix (Fin (k (deg i))) Unit 𝕌), row = (G.row i).map A.ι ∧ col = (G.col i).map A.ι := ⟨_, _, rfl, rfl⟩
  let Q := R _ (G.isConvex i)
  have first (w) : col *ᵥ row *ᵥ w = (Q.U.map 𝐞).map N.Φ *ᵥ (Q.P.map 𝐞).map N.Φ *ᵥ (Q.V.map 𝐞).map N.Φ *ᵥ w := by
    have e : col * row = _ := (congrArg₂ _ c r).trans ((Matrix.map_mul (f := A.ι)).symm.trans ((congrArg (Matrix.map · A.ι) (G.col_row i)).trans (Sites.ι_act R (.one (G.isConvex i)))))
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.map_mul]; rw [e, ← Sites.Row.mat_one]
  have second (w) : (Q.V.map 𝐞).map N.Φ *ᵥ (Q.U.map 𝐞).map N.Φ *ᵥ w = (Q.P.map 𝐞).map N.Φ *ᵥ w := by rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, Sites.Row.inv]
  have fixed (x : Unit → 𝕌) : (Q.P.map 𝐞).map N.Φ *ᵥ (Q.V.map 𝐞).map N.Φ *ᵥ col *ᵥ x = (Q.V.map 𝐞).map N.Φ *ᵥ col *ᵥ x := by
    have e : col *ᵥ x = MulOpposite.op (x ()) • (A.ι ∘ Sites.slice G i 1) := funext fun _ => by simp [c, Matrix.mulVec, dotProduct, Sites.slice]; rfl
    have linear (m : Matrix (Fin (k (deg i))) (Fin (k (deg i))) 𝕌) (v : Fin (k (deg i)) → 𝕌) : m *ᵥ MulOpposite.op (x ()) • v = MulOpposite.op (x ()) • m *ᵥ v := (Mx.lin m).map_smul _ v
    rw [e]; erw [linear, linear]; exact congrArg _ (Sites.point_one G i 1)
  have kept (x : Unit → 𝕌) : A.ι z * (row *ᵥ col *ᵥ x) () = A.ι t * (A.ι z * x ()) := by
    rw [← mul_assoc, ← map_mul, ← keeps, map_mul, mul_assoc, Matrix.mulVec_mulVec, show row * col = _ from (congrArg₂ _ r c).trans (Matrix.map_mul (f := A.ι)).symm]
    exact congrArg _ (mulVec_one ((G.row i * G.col i).map A.ι) x ())
  choose m eq using fun s => show A.ι z * (row * (Q.U.map 𝐞).map N.Φ : Matrix Unit (Fin (k (deg i))) 𝕌) () s ∈ A'.ι.toRingHom.range by
    rw [Matrix.mul_apply, r]
    refine Subring.mul_mem _ low (Subring.sum_mem _ fun a _ => Subring.mul_mem _ ?_ (field.within.const _))
    obtain ⟨x, e⟩ := (G.const ⟨i, a⟩).1
    obtain ⟨u, k, m⟩ := (Sites.inner R).κ_mem x
    exact Set.mem_of_eq_of_mem ((congrArg A.ι e).symm.trans k) (consts u m)
  have zero (w) : (Matrix.of fun _ : Unit => m).map A'.ι *ᵥ w = 0 ↔ A.ι z * (row *ᵥ (Q.U.map 𝐞).map N.Φ *ᵥ w) () = 0 := by
    rw [Matrix.mulVec_mulVec, show (Matrix.of fun _ : Unit => m).map A'.ι = A.ι z • (row * (Q.U.map 𝐞).map N.Φ) from Matrix.ext fun _ => eq, Matrix.smul_mulVec, funext_iff]
    exact Unique.forall_iff
  refine ⟨_, Q, Z, Unit, inferInstance, .of fun _ => m, mat, fun v => (G.zeros_iff cuts.out cuts.keeps i).trans (.trans ?_ (zero _).symm), near.close ?_⟩
  · have e : (Q.U.map 𝐞).map N.Φ *ᵥ Z.map N.Φ *ᵥ ((R₀ _ (G.isConvex i)).V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ v) = A.ι ∘ (π.app (deg i) *ᵥ v) := by
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.map_mul]
      exact (congrArg (Matrix.mulVec · (A.ι ∘ v)) val.symm).trans (funext (A.ι.toRingHom.map_mulVec (π.app (deg i)) v)).symm
    rw [e, r, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, funext_iff]
    exact Unique.forall_iff.trans ((map_eq_zero_iff A.ι A.ι.injective).symm.trans (Eq.congr_left ((map_mul ..).trans (congrArg _ (A.ι.toRingHom.map_mulVec (G.row i) _ ())))))
  obtain ⟨s, inverse⟩ := Prime.Inner.exists_inverse (cutRows Γ Q ((Matrix.of fun _ : Unit => m).map j))
  let f : (Unit → 𝕌) →ₗ[𝕌ᵐᵒᵖ] (Σ _ : Unit, Fin (k (deg i))) → 𝕌 := .funLeft _ _ (·.2) ∘ₗ Mx.lin ((Q.V.map 𝐞).map N.Φ) ∘ₗ Mx.lin col
  have kernel : Mx.img ((1 - s * cutRows Γ Q ((Matrix.of fun _ : Unit => m).map j)).map Φ) = (Mx.lin (Matrix.of fun _ _ : Unit => A.ι z)).ker.map f := by
    have rows : (cutRows Γ Q ((Matrix.of fun _ : Unit => m).map j)).map Φ = (((Matrix.of fun _ : Unit => m).map A'.ι).fromRows ((Q.P.map 𝐞).map N.Φ - 1)).submatrix id (·.2) :=
      Matrix.ext fun | .inl _, _ => field.val _ | .inr a, b => (map_sub ..).trans (congrArg₂ _ (field.comp _) (congrFun₂ (Matrix.map_one Φ Φ.map_zero Φ.map_one) a b.2))
    rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, Matrix.map_mul, ← ker_eq_img (by simpa only [Matrix.map_mul] using congrArg (Matrix.map · Φ) inverse), rows]
    ext w; change _ *ᵥ w = 0 ↔ _
    rw [mulVec_unit, Matrix.fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff, Matrix.sub_mulVec, sub_eq_zero, Matrix.one_mulVec, zero]
    have null (x) : x ∈ (Mx.lin (Matrix.of fun _ _ : Unit => A.ι z)).ker ↔ A.ι z * x () = 0 := funext_iff.trans (Unique.forall_iff.trans (Eq.congr_left (mulVec_one (Matrix.of fun _ _ : Unit => A.ι z) x ())))
    refine ⟨fun ⟨a, b⟩ => ⟨_, (null _).2 a, funext fun r => congrFun (g := (w ⟨(), ·⟩)) (show _ *ᵥ col *ᵥ _ = _ by simp only [first, second, b]) r.2⟩, ?_⟩
    rintro ⟨x, a, rfl⟩
    refine ⟨show _ * (row *ᵥ _ *ᵥ (Q.V.map 𝐞).map N.Φ *ᵥ col *ᵥ x) () = 0 from ?_, fixed x⟩
    rw [← fixed, ← first, kept, kept, (null x).1 a, mul_zero, mul_zero]
  have line : Sites.line G i q = (Mx.img (Matrix.of fun _ _ : Unit => A.ι q)).map f := by
    rw [show Mx.img (Matrix.of fun _ _ : Unit => A.ι q) = 𝕌ᵐᵒᵖ ∙ fun _ => A.ι q from le_antisymm (by
      rintro _ ⟨x, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨.op (x ()), funext fun _ => (Fintype.sum_unique fun u => A.ι q * x u).symm⟩)
        ((Submodule.span_singleton_le_iff_mem ..).2 ⟨1, funext fun r => (mulVec_one (Matrix.of fun _ _ : Unit => A.ι q) 1 r).trans (mul_one _)⟩), Submodule.map_span, Set.image_singleton]
    have e : A.ι ∘ Sites.slice G i q = col *ᵥ fun _ => A.ι q := funext fun a => by rw [mulVec_one, c]; exact map_mul A.ι (G.V ⟨i, a⟩ ()) q
    exact congrArg (fun v : Fin (k (deg i)) → 𝕌 => 𝕌ᵐᵒᵖ ∙ fun r : Σ _ : Unit, Fin (k (deg i)) => ((Q.V.map 𝐞).map N.Φ *ᵥ v) r.2) e
  have size (x) : ‖A.ι x‖ = ‖x‖ := norm_hom A.ι.toRingHom x
  have pinned := close_kernel f (z := A.ι z) (q := A.ι q) (ζ := ζ) (by rw [← map_mul, size]; exact pin.1) (by rw [size, size]; exact pin.2)
  rw [← kernel, ← line] at pinned
  rw [cutRow, ker_eq_img inverse]
  exact ⟨(relLength_img_map_opField Φ ..).ge.trans ((relLength_triangle₂ ..).trans (add_le_add pinned.1 close.1)), (relLength_img_map_opField Φ ..).ge.trans ((relLength_triangle₂ ..).trans ((add_le_add close.2 pinned.2).trans_eq (add_comm ..)))⟩

set_option maxHeartbeats 800000 in
theorem IsEmbeddedBoundedField.solves_one {A' : B.Tame tripleUltrafilter} {Φ} {j : Op A'.L →+* Up Γ.E} (field : IsEmbeddedBoundedField Γ N loc A' Φ j) {V M : Y.Mod H} {L₀ : Flat fun _ => V} {L' : Flat fun _ => M}
    {k₀ : Deg H → ℕ} {R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (k₀ a)} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L' (a + o) (k a)} {deg : ι → Deg H}
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (G : (Sites.inner R).Folding deg) {p : (Sites.inner R).Poles N.splits} {π : (Sites.inner R₀).Map (Sites.inner R)} {g : V ⟶ M} (i)
    {Z : Matrix (Fin (k (deg i))) (Fin (k₀ (deg i))) (Up F)} (mat : NearSectionPair.IsMatrix g (R₀ _ (G.isConvex i)).1.1 (R _ (G.isConvex i)).1.1 Z)
    (val : (π.app (deg i)).map A.ι = ((R _ (G.isConvex i)).U.map 𝐞 * Z * (R₀ _ (G.isConvex i)).V.map 𝐞 : Matrix _ (Fin (k₀ (deg i))) _).map N.Φ)
    (consts : ∀ u : _ → B.E, (∀ q, u q ∈ B.consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range A'.ι) {D ε} (out : B.rows ⊆ Dᶜ) (pos : 0 < ε) :
    Solves Γ L' j (R₀ _ (G.isConvex i)) g (· ∈ G.zeros p D π 1 (deg i)) ⊥ ε := by
  have none {K : Type} [OpField K] : Mx.img (0 : Matrix (Σ _ : Unit, Fin (k (deg i))) Unit K) = ⊥ := le_bot_iff.1 (by rintro _ ⟨v, rfl⟩; exact Matrix.zero_mulVec v)
  simpa only [mul_zero, zero_add] using field.solves G i mat val consts (p := p) (z := 1) (q := 0) (ζ := 0) (δ := 0) (ε := ε) (U := ⊥) (β := Unit) (y := 0)
    ⟨out, .of_fixed smul_one, fun x _ _ => ⟨x, by simp⟩⟩ ⟨1, by simp⟩ (by simp) ⟨_, _, .bot, by simp [none, Prime.Yoneda.Close, xs, pos.le], .of_forall fun n => by
      rw [show Sites.family T L' (deg i) o ⊥ (n, n) = ⊥ from le_bot_iff.1 fun _ m => funext fun _ => m]; simp [Prime.Yoneda.Close, xs]; positivity⟩
    (by rw [Matrix.map_zero _ Φ.map_zero, none, show Sites.line G i 0 = ⊥ by simp [← Pi.zero_def]]; simp [Prime.Yoneda.Close, xs])

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
