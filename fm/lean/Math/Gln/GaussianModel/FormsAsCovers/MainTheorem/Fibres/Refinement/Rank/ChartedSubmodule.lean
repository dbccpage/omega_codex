import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.LengthComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Matrix
open Grand.Limit (Divisors IsConvex)
open Model.Over (Flat)
open FormsAsCovers.Summit.Prime (many)

variable {P F Ω C α β γ : Type} [OpField F] [OpField Ω] [OpField C] [Fintype α] [Fintype β] [Fintype γ]

theorem exists_aside {σ : Type} [MulAction 𝔖 σ] [Nominal σ] {V : Set Site} {s : σ} (off : Lies Vᶜ s) (few : V.Countable) (J : Site ↪ Site) :
    ∃ g : 𝔖, (∀ t ∈ V, g t = t) ∧ Lies (J '' .univ) (g • s) := by
  obtain ⟨K, apart⟩ := exists_avoid (few.preimage J.injective)
  obtain ⟨g, fix, on⟩ := Prime.exists_within s few (Set.subset_union_left (t := J '' .univ)) ((Set.infinite_range_of_injective (K.trans J).injective).mono
    (Set.range_subset_iff.2 fun t => ⟨.inr ⟨_, trivial, rfl⟩, apart.notMem_of_mem_left ⟨t, rfl⟩⟩))
  obtain ⟨T, sub, count, same⟩ := off
  have moved : Lies (g '' T) (g • s) := ⟨_, le_rfl, count.image _, fun x e => by
    simpa [mul_smul, inv_smul_eq_iff] using same (g⁻¹ * x * g) fun t m => by simp [e _ ⟨t, m, rfl⟩]⟩
  refine ⟨g, fix, (on.inter moved).mono ?_⟩
  rintro _ ⟨m, t, n, rfl⟩
  exact m.resolve_left fun k => sub n (g.injective (fix _ k) ▸ k)

theorem exists_gen (N : Submodule Cᵐᵒᵖ (α → C)) : ∃ x : Matrix α α C, Mx.img x = Rk.closure N := by
  classical exact (Mx.saturated_iff_img.1 (saturated_closure N)).imp fun _ k => k.2.symm

def widen (j : C →+* F) (N : Submodule Cᵐᵒᵖ (α → C)) := Mx.img ((exists_gen N).choose.map j)

theorem img_map_le (j : C →+* F) {a : Matrix α β C} {b : Matrix α γ C} (le : Mx.img a ≤ Mx.img b) : Mx.img (a.map j) ≤ Mx.img (b.map j) := by
  classical
  choose w k using fun c => Mx.mem_img.1 (le (Mx.mem_img.2 ⟨Pi.single c 1, rfl⟩))
  rw [show a = b * (of w)ᵀ from Matrix.ext fun r c => by simpa using! (congrFun (k c) r).symm, Matrix.map_mul, Mx.img_mul]
  exact LinearMap.map_le_range

theorem widen_bot (j : C →+* F) : widen j (⊥ : Submodule Cᵐᵒᵖ (α → C)) = ⊥ := le_bot_iff.1 <| by
  have le : Mx.img (exists_gen (⊥ : Submodule Cᵐᵒᵖ (α → C))).choose ≤ Mx.img (0 : Matrix α α C) := by
    rw [(exists_gen _).choose_spec]; exact Prime.Yoneda.closure_le (Prime.Inner.saturated_img _) bot_le
  exact (img_map_le j le).trans (by rintro _ ⟨_, rfl⟩; simp)

theorem widen_le (j : C →+* F) {N : Submodule Cᵐᵒᵖ (α → C)} {N'} {m : Matrix β α C} (l : N.map (Mx.lin m) ≤ N') : (widen j N).map (Mx.lin (m.map j)) ≤ widen j N' := by
  rw [widen, ← Mx.img_mul, ← Matrix.map_mul]; apply img_map_le
  rw [Mx.img_mul, (exists_gen _).choose_spec, (exists_gen _).choose_spec]
  exact Submodule.map_le_iff_le_comap.2 (Prime.Yoneda.closure_le ((saturated_closure N').comap _) (Submodule.map_le_iff_le_comap.1 (l.trans (Rk.le_closure ..))))

theorem le_widen (j : C →+* F) {N : Submodule Cᵐᵒᵖ (α → C)} {N'} {m : Matrix β α C} (l : N' ≤ N.map (Mx.lin m)) : widen j N' ≤ (widen j N).map (Mx.lin (m.map j)) := by
  rw [widen, widen, ← Mx.img_mul, ← Matrix.map_mul]
  refine img_map_le j ((exists_gen _).choose_spec.trans_le (Prime.Yoneda.closure_le (Prime.Inner.saturated_img _) (l.trans ?_)))
  rw [Mx.img_mul, (exists_gen _).choose_spec]; exact Submodule.map_mono (Rk.le_closure ..)

theorem mass_widen (j : C →+* F) {α : γ → Type} [∀ i, Fintype (α i)] (N : ∀ i, Submodule Cᵐᵒᵖ (α i → C)) (m : ∀ i, Matrix β (α i) C) :
    mass (⨆ i, (widen j (N i)).map (Mx.lin ((m i).map j))) = mass (⨆ i, (N i).map (Mx.lin (m i))) := by
  have join {C : Type} [OpField C] (m : ∀ i, Matrix β (α i) C) : mass (⨆ i, Mx.img (m i)) = Mx.rk (of fun r (c : Σ i, α i) => m c.1 r c.2) := by
    rw [← mass_img, Prime.img_columns, iSup_sigma]; exact congrArg _ (iSup_congr fun _ => Prime.img_columns _)
  simp only [widen, ← Mx.img_mul, ← Matrix.map_mul]
  refine (join _).trans ((Mx.rk_map (φ := j) (norm_hom j) (of fun r (c : Σ i, α i) => (m c.1 * (exists_gen (N c.1)).choose) r c.2)).trans ((join fun i => m i * (exists_gen (N i)).choose).symm.trans ?_))
  simp only [Mx.img_mul, (exists_gen _).choose_spec, ← Finset.sup_univ_eq_iSup]
  have le := Finset.sup_mono_fun (s := .univ) fun i _ => Submodule.map_mono (f := Mx.lin (m i)) (show N i ≤ Rk.closure (N i) from Rk.le_closure ..)
  exact (sub_nonpos.1 ((mass_sub le).trans_le ((Prime.xs_sup_le_card_mul fun i k => (relLength_mono₂ le_rfl (Finset.le_sup (f := fun i => (N i).map (Mx.lin (m i))) k)).trans ((relLength_map_le₂ ..).trans_eq
    ((mass_sub (Rk.le_closure ..)).symm.trans (sub_eq_zero.2 (mass_closure _))))).trans_eq (mul_zero _)))).antisymm (mass_mono le)

theorem xs_widen_widen (j : C →+* F) (N N' : Submodule Cᵐᵒᵖ (α → C)) : xs (widen j N) (widen j N') = xs N N' := by
  classical
  have key (N N' : Submodule Cᵐᵒᵖ (α → C)) : mass (widen j N ⊔ widen j N') = mass (N ⊔ N') := by
    have one {C : Type} [OpField C] : Mx.lin (1 : Matrix α α C) = .id := LinearMap.ext one_mulVec
    have := mass_widen (α := fun _ : Bool => α) j (cond · N N') fun _ => (1 : Matrix α α C)
    rwa [iSup_bool_eq, iSup_bool_eq, Matrix.map_one _ j.map_zero j.map_one, one, one, Submodule.map_id, Submodule.map_id, Submodule.map_id, Submodule.map_id, Bool.cond_true, Bool.cond_false] at this
  rw [relLength_eq_mass_sup_sub, relLength_eq_mass_sup_sub, key, ← sup_idem (widen j N'), key, sup_idem]

variable [Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b h o : Deg H} {E : 𝕐.Sheaf H} {L : Flat fun _ => E.M}
  [Consts 𝕐.C F] [Serves 𝕐.C F] {S : Exchange 𝕐.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ}
  (R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)) (j : C →+* Up W.E) (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Cᵐᵒᵖ))

structure Coords where
  ι {a : Deg H} : IsConvex a.1 → M.obj a →ₗ[Cᵐᵒᵖ] Fin (k a) → C
  inj {a : Deg H} (p : IsConvex a.1) : Function.Injective (ι p)
  comm {a b : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) {z : Subring.center 𝕐.Ring} : z.1 ∈ 𝕐.all.sec ↑(b - a) → ∀ v,
    j ∘ ι q ((M.act a b (𝕐.all.of (b - a) z)).hom v) = W.lift ((R a p).mat (R b q) fun _ => z) *ᵥ (j ∘ ι p v)

namespace Coords
variable {W R j M} (c : Coords W R j M) (holds : Sites.Holds W R j) (p : IsConvex a.1) (q : IsConvex b.1) {X Y : Generic.Part M}

variable (J X) in
def Keeps : Prop := ∀ ⦃a b : Deg H⦄ ⦃s : ℕ × ℕ × ℕ → 𝕐.Ring⦄ (m : Prime.Joins a b s), IsConvex (b - a).1 → ∀ v ∈ X.row a, ∃ w ∈ X.row b,
  j ∘ c.ι m.2 w = W.lift ((R a m.1).mat (R b m.2) (QuaternionForms.move J s)) *ᵥ (j ∘ c.ι m.1 v)

def frame : M.obj a →ₗ[Cᵐᵒᵖ] (Σ _ : Unit, Fin (k a)) → C := Mx.lin (of fun r i => (holds.bounds.const ((R a p).V (Sigma.snd r) i)).choose) ∘ₗ c.ι p

theorem frame_apply (v r) : j (c.frame holds p v r) = (W.lift ((R a p).V.map (emb _ (Up F))) *ᵥ (j ∘ c.ι p v)) r.2 :=
  (map_sum j _ .univ).trans (Finset.sum_congr rfl fun i _ => (j.map_mul ..).trans (congrArg (· * j (c.ι p v i)) (holds.bounds.const ((R a p).V r.2 i)).choose_spec))

theorem frame_step {s v w} (free : T.IsFree (a + o) (b + o) (QuaternionForms.move T.free s)) (e : j ∘ c.ι q w = W.lift ((R a p).mat (R b q) s) *ᵥ (j ∘ c.ι p v)) {m : Matrix _ _ C}
    (val : m.map j = Sites.step W R p q s) : m *ᵥ c.frame holds p v = c.frame holds q w := funext fun r => Prime.injective_hom j <| by
  have : (R b q).V.map (emb _ (Up F)) * (R a p).mat (R b q) s = NearSectionPair.sec (R a p).1 (R b q).1 (QuaternionForms.move T.free s) * (R a p).V.map (emb _ (Up F)) := by
    simp only [Sites.Row.mat, ← Matrix.mul_assoc, Sites.rows_inv]; rw [NearSectionPair.sec_eq _ _ free, NearSectionPair.one_mat]
  replace this := congr((Matrix.map $this (Prime.Yoneda.up W.j).toRingHom *ᵥ (j ∘ c.ι p v)) r.2)
  simp only [Matrix.map_mul, ← mulVec_mulVec] at this
  rw [j.map_mulVec, val, frame_apply, e]
  exact .trans (by rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_unique]; simp only [Function.comp_apply, frame_apply]; rfl) this.symm

theorem isFree_scalar {z : Subring.center 𝕐.Ring} (m : z.1 ∈ 𝕐.all.sec ↑(b - a)) : T.IsFree (a + o) (b + o) (QuaternionForms.move T.free fun _ => z.1) :=
  let ⟨γ, e⟩ := exists_mover (.refl _) z.1; e.trans (smul_center γ z) ▸ (fresh_left Set.countable_empty (by simp) (by rwa [add_sub_add_right_eq_sub])).free

theorem frame_injective : Function.Injective (c.frame holds p) := (injective_iff_map_eq_zero _).2 fun v z => (map_eq_zero_iff _ (c.inj p)).1 <| funext fun i => Prime.injective_hom j <| by
  have e := c.comm p p (z := 1) (𝕐.all.one (by simp)) v
  have : W.lift ((R a p).V.map (emb _ (Up F))) *ᵥ (j ∘ c.ι p v) = 0 := funext fun i => (c.frame_apply holds p v ⟨(), i⟩).symm.trans (by simp [z])
  rw [sub_self, show 𝕐.all.of (0 : Deg H) (1 : Subring.center 𝕐.Ring).1 = 1 from Tests.Filtration.of_one, M.act_one, Sites.Row.mat, Plane.lift,
    show ⇑(Prime.Yoneda.up W.j) = (Prime.Yoneda.up W.j).toRingHom from rfl, Matrix.map_mul, ← mulVec_mulVec] at e
  exact (congrFun (e.trans ((congrArg _ this).trans (mulVec_zero _))) i).trans j.map_zero.symm

include holds in
theorem exists_step {s} (m : Prime.Joins a b s) : ∃ x : Matrix _ _ C, x.map j = Sites.step W R p q s := by choose x e using holds.mem m; exact ⟨of x, Matrix.ext e⟩

variable (X) in
abbrev row : Sites.Space W k a := widen j ((X.row a).map (c.frame holds p))

variable {c}

theorem Keeps.le (kept : c.Keeps J X) {s} (m : Prime.Joins a b s) (cv : IsConvex (b - a).1) (on : Lies (J '' .univ) s) :
    (c.row holds p X).map (Mx.lin (Sites.step W R p q s)) ≤ c.row holds q X := by
  obtain ⟨⟨x, e⟩, s, -, rfl⟩ := And.intro (exists_step holds p q m) (exists_unmoved on)
  obtain ⟨g, eq⟩ := exists_move_eq J s
  refine e ▸ widen_le j ?_
  rintro _ ⟨_, ⟨v, i, rfl⟩, rfl⟩
  exact (kept (s := s) ⟨p, q, fun i => by simpa [eq] using 𝕐.hasSwaps.copy g⁻¹ (m.3 i)⟩ cv v i).imp fun _ => .imp_right fun k => (c.frame_step holds p q (Sites.isFree_move m cv) k e).symm

def Keeps.sub (kept : c.Keeps J X) : Sites.Sub W R j where
  row p := c.row holds p X
  bounded {a} p := ⟨fun v m => by
    have one : Prime.Joins a a (1 : ℕ × ℕ × ℕ → 𝕐.Ring) := ⟨p, p, fun _ => 𝕐.all.one (by simp)⟩
    obtain ⟨x, e⟩ := exists_step holds p p one
    have zero := widen_le j (N := (X.row a).map (c.frame holds p)) (N' := ⊥) (m := x - 1) (by
      rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
      have k := c.comm p p (z := 1) (one.3 0) v
      rw [sub_self, show 𝕐.all.of (0 : Deg H) (1 : Subring.center 𝕐.Ring).1 = 1 from Tests.Filtration.of_one, M.act_one] at k
      exact (sub_mulVec ..).trans (sub_eq_zero.2 ((c.frame_step holds p p (isFree_scalar (z := 1) (one.3 0)) k e).trans (one_mulVec _).symm))) ⟨v, m, rfl⟩
    rw [widen_bot, Matrix.map_sub _ j.map_sub, e, Matrix.map_one _ j.map_zero j.map_one] at zero
    funext i
    simpa [mulVec, dotProduct, Fintype.sum_sigma, NearSectionPair.Room.column, Sites.move_one, NearSectionPair.sec_one] using congrFun ((sub_eq_zero.1 ((sub_mulVec (Sites.step W R p p 1) 1 v).symm.trans ((Submodule.mem_bot _).1 zero))).trans (one_mulVec v)) ⟨(), i⟩, _, _, _, rfl⟩
  keeps {a b} p q cv := by
    obtain ⟨e, ker⟩ := Prime.exists_equations j (exists_gen ((X.row b).map (c.frame holds q))).choose
    obtain ⟨Φ, x, y, mat⟩ := holds.exists_sides (p := p) (q := q) cv (e.map j) ((exists_gen ((X.row a).map (c.frame holds p))).choose.map j)
    have iff {s} (m : Prime.Joins a b s) : (c.row holds p X).map (Mx.lin (Sites.step W R p q s)) ≤ c.row holds q X ↔ x * ((Sites.inner R).act a b s).map A.ι * y = 0 := by
      rw [mat m, ← Matrix.map_zero Φ Φ.map_zero, (Matrix.map_injective (Prime.injective_hom Φ)).eq_iff, row, widen, ← Mx.img_mul, Matrix.ext_iff_mulVec]
      exact Set.range_subset_iff.trans (forall_congr' fun v => (ker _).trans (by simp [Matrix.mul_assoc]))
    obtain ⟨V, few, on⟩ := Prime.Inner.Folding.exists_sites (Sites.inner R) (fun i j => x i j, fun i j => y i j)
    refine ⟨V, few, fun s m off => (iff m).2 ?_⟩
    obtain ⟨g, fix, here⟩ := exists_aside off few J
    have moved : Prime.Joins a b (g • s) := ⟨p, q, (𝕐.hasSwaps.copy g <| m.3 ·)⟩
    have zero := (iff moved).1 (kept.le holds p q moved cv here)
    have rows (t) (m : t ∈ B.rows) := g.viaEmbedding_apply_of_notMem N.site t (N.range_site ▸ not_not.2 m)
    rw [(Sites.inner R).smul m rows (g.viaEmbedding_apply N.site)] at zero
    obtain ⟨_, sub, -, same⟩ := on
    replace same := Prod.ext_iff.1 (same (g.viaEmbedding N.site) fun t m => (sub m).elim (rows t) fun ⟨t, m, e⟩ => e ▸ (g.viaEmbedding_apply ..).trans (congrArg _ (fix t m)))
    have l (i j) : g.viaEmbedding N.site • x i j = x i j := congrFun₂ same.1 i j; have r (i j) : g.viaEmbedding N.site • y i j = y i j := congrFun₂ same.2 i j
    exact Matrix.ext fun i j => (smul_eq_zero_iff_eq (g.viaEmbedding N.site)).1 (by simpa [mul_apply, Finset.smul_sum, l, r, map_smul] using congrFun₂ zero i j)

variable (x : c.Keeps J X) (y : c.Keeps J Y)

theorem Keeps.sub_mono (l : X ≤ Y) : x.sub holds ≤ y.sub holds := fun ⟨a, p⟩ v m =>
  widen_le j (m := 1) (N := (X.row a).map (c.frame holds p)) (by rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨v, l a m, (one_mulVec _).symm⟩) ⟨v, m, by simp⟩

theorem Keeps.excess_submodule_row_eq : xs ((y.sub holds).row p) ((x.sub holds).row p) = ex (Y.row a) (X.row a) :=
  (xs_widen_widen ..).trans ((relLength_map_left ..).trans (congrArg _ (Submodule.comap_map_eq_of_injective (c.frame_injective holds p) _)))

theorem Keeps.isSteady (cv : IsConvex h.1) {δ : ℝ} (pos : 0 < δ) (small : IsConvex (h - T.deg (δ, δ)).1)
    (onto : ∀ t : ℕ, IsConvex (t • h - T.deg (δ, δ)).1 → X.row (t • h) ≤ (X.row _).map (M.act (t • h - T.deg (δ, δ)) _ (𝕐.all.of (T.deg (δ, δ)) 1)).hom) : (x.sub holds).IsSteady cv := by
  refine ⟨δ, pos, small, fun t p => ?_⟩
  have one : (1 : Subring.center 𝕐.Ring).1 ∈ 𝕐.all.sec ↑(t • h - (t • h - T.deg (δ, δ))) := 𝕐.all.one (by rw [sub_sub_cancel]; exact T.nonneg ⟨pos.le, pos.le⟩)
  obtain ⟨m, e⟩ := exists_step holds p (many cv t) (s := 1) ⟨p, many cv t, fun _ => one⟩
  rw [relLength_eq_mass_sup_sub, sup_eq_right.2, sub_self]
  refine e ▸ le_widen j ?_
  rintro _ ⟨_, k, rfl⟩
  obtain ⟨v, i, rfl⟩ := onto t p k
  exact ⟨_, ⟨v, i, rfl⟩, c.frame_step holds p _ (isFree_scalar one) (by simpa only [sub_sub_cancel] using! c.comm p (many cv t) one v) e⟩

set_option maxHeartbeats 800000 in
theorem Keeps.defect_submodule_eq [HasLengths M] (cv : IsConvex h.1) {z : Fin (d + 1) → Subring.center 𝕐.Ring} (mem : ∀ i, (z i).1 ∈ 𝕐.all.sec h) (V : GradedSubmodules M) (same : V.1 = X.row) (t : ℕ) :
    (x.sub holds).scalarKoszulHomology cv z t = submoduleKoszulLength (𝕐.all.cen h <| z ·) h V (t • h) := by
  have p (A : Finset (Fin (d + 1))) := many cv (t + A.card)
  have deg (A B : Finset (Fin (d + 1))) : (t + B.card) • h - (t + A.card) • h = B.card • h - A.card • h := by rw [add_nsmul, add_nsmul, add_sub_add_left_eq_sub]
  have coef (A B) : (Koszul.coef z B A).1 ∈ 𝕐.all.sec ↑((t + B.card) • h - (t + A.card) • h) := by
    rw [deg, Koszul.coef, AddSubmonoidClass.coe_finsetSum]; exact sum_mem (coef_term mem B A)
  choose m e using fun A B => exists_step holds (p A) (p B) ⟨p A, p B, fun _ => coef A B⟩
  rw [defect_koszul_rows V mem (c := fun A => (t + A.card) • h) fun _ => (add_nsmul ..).symm, same]
  refine congrArg₂ (· - 2 * ·) (Finset.sum_congr rfl fun A _ => ((congrArg _ (widen_bot j).symm).trans (xs_widen_widen ..)).trans (length_map_of_injective (c.frame_injective holds _) _)) ?_
  rw [Finset.sup_univ_eq_iSup, ← length_map_of_injective (f := .piMap (c.frame holds <| p ·)) (.piMap fun _ => c.frame_injective holds _)]
  refine .trans (congrArg _ (iSup_congr fun A => congrArg (fun m => Submodule.map (Mx.lin m) _) (Matrix.ext fun r i => (congrFun₂ (e A r.1) ⟨(), r.2⟩ i).symm)))
    ((mass_widen j (fun A => (X.row _).map (c.frame holds (p A))) fun A => of fun (r : Σ B, Fin (k ((t + Finset.card B) • h))) i => m A r.1 ⟨(), r.2⟩ i).trans ?_)
  let join : (∀ B : Finset (Fin (d + 1)), (Σ _ : Unit, Fin (k ((t + B.card) • h))) → C) →ₗ[Cᵐᵒᵖ] (Σ B : Finset (Fin (d + 1)), Fin (k ((t + B.card) • h))) → C :=
    ⟨⟨fun v r => v r.1 ⟨(), r.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [← length_map_of_injective (f := join) fun _ _ e => funext₂ fun B i => congrFun e (Sigma.mk B i.2)]
  simp only [← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  refine congrArg dm (iSup_congr fun A => congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun r => ?_))
  refine (congrFun (c.frame_step holds _ _ (isFree_scalar (coef A r.1)) (c.comm (p A) (p r.1) (coef A r.1) v) (e A r.1)) ⟨(), r.2⟩).trans (congrArg (c.frame holds (p r.1) · _) ?_)
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.single_apply]
  rw [Fintype.sum_eq_single A fun _ n => by rw [Pi.single_eq_of_ne n, LinearMap.map_zero], Pi.single_eq_same, deg]

end Coords
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
