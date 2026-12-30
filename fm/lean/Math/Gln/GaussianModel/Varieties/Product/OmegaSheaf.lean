import Gln.GaussianModel.Varieties.Product.ExternalProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Function Jets GaussianVarieties.Class CategoryTheory Module
open Omega (rows)
open scoped GaussianCohomology.ClassSpace

variable {R ι κ σ : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [DecidableEq ι] [Fintype κ] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {M : X.Rep R}

theorem exists_lift {E : X.Rep R} {V i} (r : Realises E V i) (j : M →ₗ[R] κ → R ⊗[Qbar] S.Ring) (smul : ∀ f m k, j (e.reduce f • m) k = j m k * 1 ⊗ₜ S.reduce f) (d)
    (h : ∀ g, ∀ m ∈ M.deg (e.degree g), j m ∈ rows S R κ (g + d) ⊓ V) : ∃ u : M ⟶ E.twist (e.degree d), ∀ m, i (u m) = j m := by
  have this (m) : j m ∈ i.range := M.induction (P := (j · ∈ i.range)) (e.degree.surjective.forall.2 fun g m k => ((r.level _).ge (h g m k)).imp fun _ => (·.2))
    (fun _ _ a b => by rw [map_add]; exact add_mem a b) m
  choose f hf using this
  refine ⟨⟨⟨⟨⟨f, fun a b => r.inj (.trans (by simp [hf]) (i.map_add ..).symm)⟩, e.surjective.forall.2 fun _ _ => r.inj (funext fun _ => .trans (by simp [hf, smul]) (r.smul ..).symm)⟩,
    fun {g m} k => ?_⟩, fun c m => r.inj (show i (f (c • m)) = i (c • f m) by simp [hf])⟩, hf⟩
  obtain ⟨g, rfl⟩ := e.degree.surjective g
  exact (congrArg E.deg (map_add ..)).le (r.inj.mem_set_image.1 ((r.level _).ge (hf m ▸ h g m k : i (f m) ∈ _)))

theorem realises_range (j : M →ₗ[R] κ → R ⊗[Qbar] S.Ring) (smul : ∀ f m k, j (e.reduce f • m) k = j m k * 1 ⊗ₜ S.reduce f)
    (h : ∀ g, ∀ m ∈ M.deg (e.degree g), j m ∈ rows S R κ g ∧ (j m = 0 → m = 0)) : Realises M j.range j := by
  obtain ⟨E, i, r, -⟩ := exists_realises_top R κ X
  obtain ⟨u, hu⟩ := exists_lift r j smul 0 fun g m k => by simpa using (h g m k).1
  refine ⟨funext hu ▸ r.inj.comp ((Mod.injective_iff u.mod).2 (e.degree.surjective.forall.2 fun g m k z => (h g m k).2 ((hu m).symm.trans ((congrArg i z).trans i.map_zero)))), smul,
    fun g => le_antisymm (Set.image_subset_iff.2 fun m k => ⟨(h g m k).1, m, rfl⟩) ?_⟩
  rintro _ ⟨k, m, rfl⟩
  have : u m ∈ (E.twist (e.degree 0)).deg (e.degree g) := (congrArg E.deg (by simp)).le (r.inj.mem_set_image.1 ((r.level g).ge ⟨(hu m ▸ k : i (u m) ∈ _), trivial⟩))
  exact ⟨_, M.proj_mem (e.degree g) m, by rw [← hu, ← hu]; exact congrArg i ((Mod.proj_hom u.mod _ m).symm.trans (Mod.proj_of_mem _ this))⟩

variable (X) in
abbrev first : Map (X.prod (X.prod X)) (X.prod X) := (Map.id X).prodMap (X.fst X)

variable (X) in
abbrev last : Map (X.prod (X.prod X)) X := (X.snd X).comp (X.snd _)

variable (X) in
def excess (u : S.ι → ℕ) (s : Finset S.Spot) (d : (X.prod X).G) : ℝ :=
  finrank Qbar ↥((X.prod X).deg d ⊓ (⨅ p ∈ s, pairIdeal X 1 u p).restrictScalars Qbar) - finrank Qbar ↥((X.prod X).deg d ⊓ (e.thick u).restrictScalars Qbar)

def Solves (u : S.ι → ℕ) (a : X.G) (ρ : ℝ) (E : X.Rep R) (f : Option S.Spot → R) : Prop := ∃ (V : Submodule R (Unit → _)) (j : _), Realises E V j ∧
  ∀ s b, rows S R _ b ⊓ V ≤ (finitePart s f).sol u b ∧ rdim R ((finitePart s f).sol u b) - rdim R ↥(rows S R _ b ⊓ V) ≤ excess X u s (a, e.degree b) * ρ

theorem unfold_ker (J : Ideal (X.prod X).A) [(X.prod X).Homog J] (f : Matrix ι κ (X.prod X).A) (g s) :
    mulMat _ (f.map (first X).ring) (unfold ι M ((X.prod X).O.sub J) g s) = 0 ↔
      ∀ φ, mulMat _ f (unfold ι M X.O g (onto R _ (evalSnd φ) (onto R _ (J.subtype.restrictScalars Qbar) s))) = 0 := by
  let F := (X.prod X).O.sub J
  let i : F →ₗ[Qbar] (X.prod X).A := J.subtype.restrictScalars Qbar
  obtain ⟨c, hc⟩ : ∃ c : Dual Qbar X.A → ext M F →ₗ[R] ext M X.O, ∀ φ z, c φ (extEquiv M F z) = extEquiv M X.O (onto R M (evalSnd φ ∘ₗ i) z) :=
    ⟨fun φ => (extEquiv M X.O).toLinearMap ∘ₗ onto R M (evalSnd φ ∘ₗ i) ∘ₗ (extEquiv M F).symm.toLinearMap, by simp⟩
  have tm (φ m y) : c φ (extEquiv M F (m ⊗ₜ y)) = extEquiv M X.O (m ⊗ₜ evalSnd φ y.1) := hc ..
  have smul (φ r z) : c φ ((first X).ring r • z) = r • c φ z := by
    obtain ⟨z, rfl⟩ := (extEquiv M F).surjective z
    refine z.inductionOn (fun m y => split_induction r (fun a b => ?_) fun _ _ a b => by simp only [map_add, add_smul, a, b]) fun _ _ a b => by simp only [map_add, smul_add, a, b]
    have this (y) : evalSnd φ ((X.fst X).ring b * y) = b * evalSnd φ y := split_induction y
      (fun _ _ => by rw [evalSnd_split, split_symm, ← mul_assoc, ← map_mul, ← split_symm, evalSnd_split, mul_smul_comm]) (by simp +contextual [mul_add])
    rw [split_symm, map_mul, show (first X).ring ((X.fst X).ring a) = (X.fst _).ring a from congrArg (·.ring a) (Map.fst_pair _ _ : (X.fst X).comp (first X) = _), show (first X).ring ((X.snd X).ring b) = (X.snd _).ring ((X.fst X).ring b) from congrArg (·.ring b) (Map.snd_pair _ _ : (X.snd X).comp (first X) = _),
      mul_smul, mul_smul, ← ext_right, ← ext_left, tm, tm, ← ext_right, ← ext_left]
    exact congrArg (fun y => extEquiv M X.O (_ ⊗ₜ y)) (this y.1)
  have zero (z) : z = 0 ↔ ∀ φ, c φ z = 0 := ⟨by simp +contextual, fun h => by
    obtain ⟨z, rfl⟩ := (extEquiv M F).surjective z
    simp only [hc, LinearEquiv.map_eq_zero_iff] at h ⊢
    exact left_ext fun μ => .trans (Subtype.ext (eq_zero_of_evalSnd fun φ => (left_over (R := R) μ (evalSnd φ ∘ₗ i) z).symm.trans (by rw [h, map_zero]))) (map_zero _).symm⟩
  have comm (φ v) : unfold ι M X.O g (onto R _ (evalSnd φ) (onto R _ i s)) v = c φ (unfold ι M F g s v) := s.inductionOn (fun _ _ => (tm ..).symm) (by simp +contextual)
  simp only [funext_iff, Pi.zero_apply]
  refine (forall_congr' fun _ => zero _).trans (forall_comm.trans (forall₂_congr fun φ k => Eq.congr_left ?_))
  rw [mulMat_apply, mulMat_apply, map_sum]
  exact Finset.sum_congr rfl fun v _ => (smul ..).trans (congrArg _ (comm ..).symm)

theorem exists_solves [Spaced M] {u : S.ι → ℕ} (pos : ∀ i, 0 < u i) {f : Matrix ι κ (X.prod X).A} {d} (hf : ∀ i j, f i j ∈ (X.prod X).deg d) {g a : X.G}
    (small : finrank Qbar (X.deg a) * (Fintype.card ι * dim M g) ≤ 1) {K : (X.prod (X.prod X)).Rep R} (k : K →ₗ[R] ι → ext M ((X.prod X).O.sub (e.thick u))) (inj : Injective k)
    (smul : ∀ (r : (X.prod (X.prod X)).A) z, k (r • z) = r • k z)
    (deg : ∀ b z, (∃ y ∈ K.deg ((last X).deg b), k y = z) ↔ (∀ v, z v ∈ (ext M _).deg (g, a, b)) ∧ mulMat _ (f.map (first X).ring) z = 0) :
    ∃ t, Solves u a (Fintype.card ι * dim M g) (K.push (last X)) t := by
  have dimT : rdim R (ι → M.Part g) = Fintype.card ι * dim M g := by simp [Class.dim]
  let F := (X.prod X).O.sub (e.thick u)
  let i : F →ₗ[Qbar] (X.prod X).A := (e.thick u).subtype.restrictScalars Qbar
  let ψ := mat (ext M X.O) f (a := 0) (b := d) (by simpa)
  let V := tens R (ι → M.Part g) (X.deg a) ⊓ (ψ.lin ∘ₗ unfold ι M X.O g).ker
  have fg : V.FG := by
    let h : tens R (ι → M.Part g) (X.deg a) →ₗ[R] (copies (ext M X.O) ι 0).Part (g, a) := ⟨⟨fun s => ⟨unfold ι M X.O g s.1, Mod.mem_pi.2 fun v =>
      show _ ∈ (ext M X.O).deg (_ + 0) by rw [add_zero]; obtain ⟨_, s, rfl⟩ := s; exact (mem_unfold M X.O g).2 ⟨s, rfl⟩ v⟩, fun _ _ => Rep.Part.ext (map_add ..)⟩, fun _ _ => Rep.Part.ext (map_smul (unfold ι M X.O g) ..)⟩
    have : (ψ.part (g, a) ∘ₗ h).ker.FG := Module.Finite.iff_fg.1 (finite_ker (M := tens R (ι → M.Part g) (X.deg a)) _)
    convert this.map (Submodule.subtype _)
    exact le_antisymm (fun s m => ⟨⟨s, m.1⟩, Rep.Part.ext m.2, rfl⟩) (Set.image_subset_iff.2 fun s m => ⟨s.2, congrArg Rep.Part.val m⟩)
  obtain ⟨p, t, mul, zero, sol⟩ := exists_problem (dimT ▸ small) fg inf_le_left pos
  let _ := Variety.Rep.instModuleCarrier (K.push (last X))
  let out : K.push (last X) →ₗ[R] K := ⟨⟨(last X).fromPush _, map_add _⟩, fun r m => Map.fromPush_pushMap ..⟩
  let j := onto R _ i ∘ₗ fold ι M F g ∘ₗ k ∘ₗ out
  have key (b m) (h : m ∈ (K.push (last X)).deg b) : j m ∈ syzygies V (e.thick u) (a, b) ∧ (j m = 0 → m = 0) := by
    obtain ⟨l, z⟩ := (deg b _).1 ⟨out m, (last X).fromPush_mem h, rfl⟩
    obtain ⟨s, q⟩ := (mem_unfold ..).1 l
    rw [show j m = onto R _ i (onto R _ (F.deg _).subtype s) from congrArg _ ((congrArg (fold ι M F g) q).symm.trans (fold_unfold ..))]
    refine ⟨mem_syzygies.2 ⟨fun μ => ?_, fun φ => ⟨mem_tens.2 fun μ => ?_, (unfold_ker ..).1 (q ▸ z) φ⟩⟩, fun z => (last X).push_eq h (zero_mem _) (inj (q.symm.trans ?_))⟩
    · rw [left_over, left_over]; exact ⟨(left μ s).2, (left μ s).1.2⟩
    · rw [left_over, left_over, left_over]; exact evalSnd_mem φ (left μ s).2
    · rw [Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective (z.trans (map_zero _).symm)]; simp
  have lev (b) : (level (K.push (last X)) b).map j = syzygies V (e.thick u) (a, b) := le_antisymm (Set.image_subset_iff.2 (key b · · |>.1)) fun s ⟨⟨r, q⟩, h⟩ => by
    let r' := onto R _ (⟨⟨fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : ↥((X.prod X).deg (a, b) ⊓ (e.thick u).restrictScalars Qbar) →ₗ[Qbar] F.deg (a, b)) r
    replace q : onto R _ i (onto R _ (F.deg _).subtype r') = s := .trans (left_ext fun μ => by simp only [r', left_over]; rfl) q
    obtain ⟨y, m, l⟩ := (deg b _).2 ⟨(mem_unfold ..).2 ⟨r', rfl⟩, (unfold_ker ..).2 fun φ => (q ▸ (Submodule.mem_iInf _).1 h φ).2⟩
    refine ⟨(last X).toPush _ b ⟨y, m⟩, (last X).toPush_mem .., .trans (congrArg (onto R _ i) ?_) q⟩
    exact (congrArg (fold ι M F g) ((congrArg k ((last X).fromPush_toPush ..)).trans l)).trans (fold_unfold ..)
  have le (s : Finset S.Spot) : e.thick u ≤ ⨅ p ∈ s, pairIdeal X 1 u p := le_iInf₂ fun p _ => by simpa using thick_le_pairIdeal (X := X) 1 u p
  have mono {J} (l : e.thick u ≤ J) (d) : syzygies V (e.thick u) d ≤ syzygies V J d := fun s m => mem_syzygies.2 ((mem_syzygies.1 m).imp_left fun h μ => (h μ).imp_right (l ·))
  have r := realises_range (LinearMap.pi (fun _ : Unit => p) ∘ₗ j) (fun y m _ => .trans (congrArg p ?_) (mul y (j m))) fun b m h =>
    ⟨fun v _ => (Problem.mem_sol.1 ((sol ∅ b).ge ⟨_, mono (le ∅) _ (key _ m h).1, rfl⟩)).1 v, fun z => (key _ m h).2 (zero _ _ (mono le_top _ (key _ m h).1) (congrFun z ()))⟩
  · refine ⟨t, _, _, r, fun s b => ?_⟩
    have this (J) := Marked.realDim_map_eq₂ (A := syzygies V J (a, e.degree b)) (g := .pi fun _ : Unit => p) fun s m z =>
      zero _ s (mem_syzygies.2 ((mem_syzygies.1 m).imp_left fun h μ => ⟨(h μ).1, trivial⟩)) (congrFun z ())
    rw [← r.level, Submodule.map_comp, lev, sol, this, this, ← dimT]
    exact ⟨Submodule.map_mono (mono (le s) _), rdim_syzygies_le V (le s) _⟩
  change onto R _ i (fold ι M F g (k ((last X).fromPush _ _))) = onto R _ _ (onto R _ i (fold ι M F g (k ((last X).fromPush _ m))))
  rw [map_smulₛₗ, smul]
  simp only [fold, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply, Pi.smul_apply, LinearEquiv.coe_coe]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨z, q⟩ := (extEquiv M F).surjective (k ((last X).fromPush _ m) v)
  rw [← q]
  refine z.inductionOn (fun m z => ?_) fun _ _ a b => by simp only [map_add, smul_add, a, b]
  rw [show (last X).ring _ = (X.snd _).ring ((X.snd X).ring (e.reduce y)) from rfl, ← ext_right, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl

omit e in
theorem exact_at {E F H : X.Mod} {i : E ⟶ F} {π : F ⟶ H} {g} (s : X.ShortExact i.hom π.hom) (a : E.Good g) (b : F.Good g) :
    (∀ m ∈ E.deg g, i m = 0 → m = 0) ∧ ∀ f ∈ F.deg g, π f = 0 → ∃ m ∈ E.deg g, i m = f := ⟨fun m h z => a.eq_zero h (s.inj m z), fun _ h z => a.exact s b h z⟩

theorem push_ker {Z : Variety Qbar} [Z.Projective] [Z.IsSmooth] (f : Map Z X) [f.Linear] {N : Z.Rep R} [Spaced N] (sh : N.IsSheaf) {x : Z.System σ} {tw} {L : Cx x.scale tw} {c}
    (split : ∀ n, L.Split c n) {B v} (pres : L.tail.tail.Presents B v) (b : Z.Bundle B) {g}
    (good : ∀ w, ∀ p ≤ 3 + Z.width, N.Good (f.deg (g + e.unit w) + tw p • x.deg)) :
    ((Rep.ker (step N L 0)).push f).Good g ∧ ((Rep.ker (step N L 0)).push f).cl = ClassSpace.push f (ClassSpace.ord R B * N.cl) := by
  have pol := e.polarises (u := 1) fun _ => one_pos
  replace good (n : ℕ) := unit_nsmul (X := X) n 1 ▸ good (n • 1)
  have G (n : ℕ) (p) (l : p ≤ 2) := good_syzygy (p := p) split sh fun j k => good n j (by omega)
  have ex (n : ℕ) (p) (l : p ≤ 1) := exact_at (shortExact_toTerm_toCoker N split p) (G n (p + 1) (by omega)) (Mod.good_pi.2 fun _ => Mod.good_twist.2 (good n p (by omega)))
  let u : syz N L 2 ⟶ Rep.ker (step N L 0) := ⟨⟨(toTerm N L 1).hom.codRestrict _ (by rintro ⟨m⟩; exact step_step N L m), (toTerm N L 1).mod.map_mem⟩, fun r m => Subtype.ext ((toTerm N L 1).comm r m)⟩
  have U (n : ℕ) : Bijective ((Rep.pushMap u f).part (g + n • e.unit 1)) := bijective_pushMap u f
    ⟨(injective_iff_map_eq_zero _).2 fun m z => Rep.Part.ext ((ex n 1 le_rfl).1 m.1 m.2 congr($(z).val.1)), fun m => by
      obtain ⟨y, l, h⟩ := (ex n 1 le_rfl).2 m.1.1 m.2 ((ex n 0 zero_le_one).1 _ ((Rep.toCoker (step N L 1)).mod.map_mem m.2) m.1.2)
      exact ⟨⟨y, l⟩, Rep.Part.ext (Subtype.ext h)⟩⟩
  have r : (syz N L 2).RegularFrom (f.deg (e.unit 1)) (f.deg g) := fun n => (Rep.Fine.of_good (G n 2 le_rfl) inferInstance inferInstance).cast (by rw [map_add, map_nsmul])
  have H (n) := bijective_pushMap (syz N L 2).toH f (Rep.bijective_toCohomology_part (G n 2 le_rfl))
  refine ⟨(good_of_ray _ pol.ample U).1 ((good_of_ray _ pol.ample H).2 (r.push _ pol (generated_unit X _)).1.good), ?_⟩
  rw [← (Rep.like_of_ray _ pol.ample U).cl, (Rep.like_of_ray _ pol.ample H).cl, ← ClassSpace.push_cl _ (isSheaf_syzygy split sh 2) pol r, ← ClassSpace.times_eq_mul b, ClassSpace.times_cl b sh]
  exact congrArg _ (syzygy_zero_like_tensor N pres).cl

theorem push_last (φ ψ : ClassSpace (X.prod X) R) (x : ClassSpace X R) : ClassSpace.push (last X) (ClassSpace.pull (first X) φ * (x ⊠ ψ)) = CorrespondenceSpace.app ψ (CorrespondenceSpace.app φ x) := by
  rw [CorrespondenceSpace.app_def, CorrespondenceSpace.app_def, ClassSpace.pull_push_snd, ClassSpace.mul_push, ClassSpace.push_push, ClassSpace.cross_eq_mul, ClassSpace.pull_mul, ClassSpace.pull_pull, mul_comm (ClassSpace.pull (X.snd _) ψ), mul_assoc]
  congr 5; exact (Map.fst_pair ..).symm

theorem exists_sheaf [Spaced M] (sh : M.IsSheaf) {u : S.ι → ℕ} (pos : ∀ i, 0 < u i) {x : (X.prod X).System σ} {tw} {L : Cx x.scale tw} {c} (split : ∀ n, L.Split c n)
    {B v} (pres : L.tail.tail.Presents B v) (bun : (X.prod X).Bundle B) {a : X.G}
    (good : ∀ w, ∀ p ≤ 3 + (X.prod (X.prod X)).width, M.Good (tw p • x.deg.1 + a) ∧ ((X.prod X).O.sub (e.thick u)).Good (tw p • x.deg.2 + a, a + e.unit w))
    (small : finrank Qbar (X.deg (tw 1 • x.deg.2 + a)) * (Fintype.card (L.V 1) * dim M (tw 1 • x.deg.1 + a)) ≤ 1) :
    ∃ (E : X.Rep R) (t : _), Spaced E ∧ Solves u (tw 1 • x.deg.2 + a) (Fintype.card (L.V 1) * dim M (tw 1 • x.deg.1 + a)) E t ∧ e.GoodFrom E.toMod a ∧
      E.cl = CorrespondenceSpace.app (ClassSpace.twist (X := X.prod X) (a, 0) (ClassSpace.ord R ((X.prod X).O.sub (e.thick u)))) (CorrespondenceSpace.app (ClassSpace.ord R B) (ClassSpace.twist a M.cl)) := by
  let N := (ext M ((X.prod X).O.sub (e.thick u))).twist (a, a, 0)
  obtain ⟨s, cl⟩ := cl_ext ((X.prod X).O.sub (e.thick u)) sh
  have deg (b p) : (last X).deg b + tw p • (x.along (first X)).deg + (show (X.prod (X.prod X)).G from (a, a, 0)) = (tw p • x.deg.1 + a, tw p • x.deg.2 + a, b) := by
    change ((0, 0, b) + tw p • ((x.deg.1, 0) + (0, x.deg.2, 0)) + (a, a, 0) : X.G × X.G × X.G) = _
    simp
  obtain ⟨t, h⟩ := exists_solves pos (maps_iff.1 (L.maps 0)) small (K := Rep.ker (step N (along L (first X)) 0)) (Rep.fromKer _).lin Subtype.val_injective (fun _ _ => rfl) fun b z => by
    rw [← deg]
    exact ⟨by rintro ⟨y, m, rfl⟩; exact ⟨Mod.mem_pi.1 m, y.2⟩, fun h => ⟨⟨z, h.2⟩, Mod.mem_pi.2 h.1, rfl⟩⟩
  have H (w) := push_ker (last X) (N := N) (s.twist _) (fun n => split_along (first X) (split n)) (presents_along B (first X) pres) (bun.pull _) (g := a + e.unit w) fun w' p l =>
    Mod.good_twist.2 (by rw [deg, add_assoc a, ← unit_add]; exact good_ext (good 0 p l).1 (good _ p l).2)
  have : Spaced N := ⟨fun _ => (Spaced.out (M := ext M ((X.prod X).O.sub (e.thick u))) _).congr (Rep.twistPart ..).symm⟩
  have : Spaced (Rep.ker (step N (along L (first X)) 0)) := inferInstance
  refine ⟨_, t, ⟨fun _ => (this.out _).congr (Rep.pushPart _ (last X) _).symm⟩, h, (H · |>.1), (H 0).2.trans ?_⟩
  rw [← push_last, ← ClassSpace.twist_cl, cl, ClassSpace.pull_ord_of_acyclic _ (have := bun.finite; .of_finite) (RightExact.acyclic_of_flatOn bun.flat (Set.mapsTo_univ ..))]
  exact congrArg (fun y => ClassSpace.push _ (_ * y)) (ClassSpace.twist_box ..)

end GaussianVarieties.Product
