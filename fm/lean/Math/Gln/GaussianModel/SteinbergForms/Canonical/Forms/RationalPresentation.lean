import Gln.GaussianModel.SteinbergForms.Canonical.Forms.SideIdeals
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.Main

noncomputable section
namespace SteinbergForms.Canonical
open CategoryTheory Matrix Finset Filter Topology Round Move Cx Theory
open Lifting (Nets)

set_option linter.unusedSectionVars false

namespace Langton
variable {n V : ℕ}

section
variable {σ : Type} {𝔅 : Bundles σ} (K : Theory 𝔅) {X A B G : Cx 𝔅} (u : A ⟶ B) (β : A ⟶ G)

def Embedding.sumLike {𝔉} (e : Embedding 𝔅 𝔉) (A B) : Like (e.obj (.sum A B)) ((e.obj A).sum (e.obj B)) :=
  { e := .refl _, line := by rintro (i | i) <;> rfl, deg _ := rfl, d := by rintro (i | i) (j | j) <;> simp }

def push : B ⟶ cone (lift u β) := lift (𝟙 B) 0 ≫ toMappingCone _

theorem push_null : Null (u ≫ push u β - β ≫ lift 0 (-𝟙 G) ≫ toMappingCone _) := by
  rw [push, ← Category.assoc, ← Category.assoc, ← Preadditive.sub_comp]; convert (exact_cokernel₂ (lift u β)).null; ext (_ | _) <;> simp

theorem push_le (g : X ⟶ B) : K.ρ (g ≫ push u β) + K.ρ u ≤ K.ρ (desc (lift g 0) (lift u β)) := by
  have i := K.frobenius (lift 0 (𝟙 _)) (desc (lift g 0) (lift u β)) (toMappingCone (lift u β))
  have j := K.le_right (lift (𝟙 _) 0) (desc (lift g 0) (lift u β) ≫ toMappingCone (lift u β))
  have k := K.le_left (lift u β) (desc (𝟙 _) 0)
  have z X : lift (0 : X ⟶ B) (0 : X ⟶ G) = 0 := by ext1; simp
  simp [desc_comp, push, reassoc_of% comp_lift, of_null K (exact_cokernel₂ _).null, z] at i j k ⊢; linarith

theorem le_push : K.ρ β + K.ρ u ≤ K.h A + K.ρ (u ≫ push u β) := by
  have i := K.frobenius (lift (𝟙 _) 0) (desc (lift u 0) (lift u β)) (desc 0 (𝟙 _))
  have j := K.ghost (exact_cokernel₂ (lift u β)) (desc (lift u 0) (lift u β)) (𝟙 _)
  have k := K.le_left (lift u (0 : A ⟶ G)) (desc (𝟙 _) 0)
  grw [Category.comp_id, desc_comp, K.desc_le (_ ≫ _), K.le_source (_ ≫ 𝟙 _)] at j
  grw [← K.le_right (lift 0 (𝟙 _)) (desc _ _ ≫ _)] at i
  simp [desc_comp, push, reassoc_of% comp_lift, of_null K (exact_cokernel₂ _).null] at i j k ⊢; linarith

end

structure Fibre.Nearly {𝔅 K r S c ν} (Y : @Fibre 𝔅 K r S n V c ν) (U : ℕ) (x : Fin 2 → ℝ) {A B E G} (h : A ⟶ B) (u : E ⟶ Y.emb.obj B) (β : E ⟶ G) : Prop where
  regular : Y.A.defect U (Abelian.image ((Y.M (Y.L.twist 0 x)).map β)) ≤ η U
  kills : ∀ w ∈ Set.Icc 0 (Forms.dg U), (Y.L.twist 0 w).ρ (Y.emb.map h ≫ push u β) ≤ η U
  spans : (Y.L.twist 0 (x + c.d fun _ => n)).ρ (ker (push u β) ≫ toMappingCone (Y.emb.map h)) ≤ η U
  iso : ∀ w ∈ Set.Icc x (Forms.dg U), (Y.L.twist 0 w).h E + (Y.L.twist 0 w).h (Y.emb.obj B) - 2 * (Y.L.twist 0 w).ρ u ≤ η U

theorem Fibre.exists_push {𝔅 K r S c ν} (Y : @Fibre 𝔅 K r S n V c ν) (L) {E B G} (u : E ⟶ B) (β : E ⟶ G) :
    ∃ f : Abelian.image ((Y.M L).map β) ⟶ Abelian.image ((Y.M L).map (push u β)),
      ∀ a, RamanujanBound.isoError (f.app a) ≤ (L.twist 0 (c.d a)).h E + (L.twist 0 (c.d a)).h B - 2 * (L.twist 0 (c.d a)).ρ u := by
  have e : (Y.M L).map (u ≫ push u β) = (Y.M L).map (β ≫ lift 0 (-𝟙 G) ≫ toMappingCone _) := by
    ext a; refine sub_eq_zero.1 (RamanujanBound.rank_eq_zero_iff.1 (.trans ?_ ((Y.rank_M L _ a).trans (of_null _ (push_null u β)))))
    exact congrArg _ (((Y.Φ L).map_sub ..).symm.trans (congrArg _ (sub_tensor ..).symm))
  let f := Limits.kernel.lift (Limits.cokernel.π ((Y.M L).map (push u β))) (Abelian.image.ι ((Y.M L).map β) ≫ (Y.M L).map (lift 0 (-𝟙 G) ≫ toMappingCone _)) <|
    (Category.assoc ..).trans (Abelian.image_ι_comp_eq_zero (by rw [← Functor.map_comp_assoc, ← e, Functor.map_comp_assoc, Limits.cokernel.condition, Limits.comp_zero]))
  have k : Abelian.factorThruImage ((Y.M L).map β) ≫ f ≫ Abelian.image.ι _ = (Y.M L).map (u ≫ push u β) := by
    rw [Limits.kernel.lift_ι, ← Category.assoc, Abelian.image.fac, e, ← Functor.map_comp]
  refine ⟨f, fun a => ?_⟩
  replace k := congr(RamanujanBound.rank (($k).app a))
  rw [Lifting.Degrees.Mod.comp_app, Lifting.Degrees.Mod.comp_app, RamanujanBound.rank_epi_comp, RamanujanBound.rank_comp_mono, rank_M] at k
  rw [RamanujanBound.isoError, RamanujanBound.len_kernel, RamanujanBound.len_cokernel, k, (rank_image ..).2, (rank_image ..).2, rank_M, rank_M]
  linarith [le_push (L.twist 0 (c.d a)) u β, sylvester (L.twist 0 (c.d a)) u (push u β)]

variable (n V) in
theorem exists_near [NeZero n] (N) : ∃ r > 0, ∃ r₀ > 0, ∀ {c : Bool → Scale} {ν : Bool → _}, Agree n (c true) (c false) (ν true) (ν false) → (c true).step 1 = (c true).step 0 →
    (∀ p s, (c p).step s ≤ r₀) → (∀ p b, ν p b ∈ Nets.within _ V) → ∀ {T}, (∀ k, n ≤ T k) → ∀ ε > 0, ∃ U, ∀ {𝔅 K S} [Bundles.Perfect 𝔅]
      (Y : ∀ p, @Fibre 𝔅 K r S n V (c p) (ν p)), Divisible 𝔅 → K.Cells → K.Passes N → (∀ p, (Y p).L.Dim N) → ∀ {A B} (h : A ⟶ B) {E G : ∀ p, Cx (Y p).𝔉} (β : ∀ p, E p ⟶ G p),
        Lines A → (∃ u ≥ (c true).d T, B.Pure u 0) → (∀ p, ∃ u, (Y p).Nearly U (-(c true).d T) h u (β p)) →
          letI x p := (Y p).α ((Y p).ranks ((Y p).L.twist 0 (-(c true).d T)) (β p)); |x true - x false| ≤ ε :=
  (compare n N).imp fun _ ⟨z, h⟩ => ⟨z, (h V).imp fun _ ⟨z, main⟩ => ⟨z, fun {c ν} agree eq small within T late ε e => by
    by_contra! no
    choose 𝔅 K S _ Y Q cells d dim A B h E G β a b near lt using no
    choose u near using near
    have tiny {f : ℕ → ℝ} (p : ∀ i, 0 ≤ f i) (l : ∀ᶠ i in atTop, f i ≤ η i) : Lifting.Tiny 1 f := (Asymptotics.isLittleO_one_iff ℝ).2 (squeeze_zero' (.of_forall p) l tendsto_η)
    have large (w : Fin 2 → ℝ) := eventually_all.2 fun s => tendsto_natCast_atTop_atTop.eventually_ge_atTop (w s)
    have R p : Nets.Regular 1 (Fibre.images (Y · p) (-(c true).d T) (β · p)) :=
      Nets.regular_iff.2 fun W => tiny (fun _ => Nets.defect_nonneg ..) ((eventually_ge_atTop W).mono fun i l => (near i p).1.trans' (Nets.defect_mono _ _ l))
    choose f error using fun p i => (Y i p).exists_push ((Y i p).L.twist 0 (-(c true).d T)) (u i p) (β i p)
    have iso p : Nets.NearIso 1 (f p) := fun a => tiny (fun _ => RamanujanBound.isoError_nonneg _) <| (large _).mono fun i l => (error p i a).trans <| by
      rw [twist_twist]; exact (near i p).iso _ ⟨le_add_of_nonneg_right ((c p).d_nonneg a), l⟩
    have P p : Fibre.Presents 1 (Y · p) (-(c true).d T) h fun i => push (u i p) (β i p) :=
      ⟨(iso p).regular.1 (R p), fun {w} l => tiny (by simp) ((large w).mono fun i k => (near i p).2 w ⟨l, k⟩), tiny (by simp) (.of_forall (near · p |>.3))⟩
    have same p := (iso p).adds (Y · p |>.α.valid.1) (P p).1 (fun i => ((Y i p).tors _).sub (Abelian.image.ι _)) fun i => ((Y i p).tors _).sub (Abelian.image.ι _)
    obtain ⟨i, l⟩ := ((((same true).add (main agree eq (small _) (small _) (within _) (within _) Q cells d (dim · _) (dim · _) (fun _ => one_pos) late a b (P true) (P false))).sub
      (same false)).def e).exists
    exact (lt i).not_ge (by simp only [Fibre.ranks_image _ _ _ _ _ (Abelian.image.fac _)] at l; simpa using l)⟩⟩

theorem exchange {σ : Type} {𝔅 : Bundles σ} (K : Theory 𝔅) {X A B G : Cx 𝔅} (g : X ⟶ A) (h : A ⟶ B) (β : B ⟶ G) :
    K.ρ (ker β ≫ toMappingCone h) ≤ K.h B - K.ρ β - K.ρ (g ≫ h) + K.ρ ((g ≫ h) ≫ β) := by
  obtain ⟨w, e⟩ := (exact_ker β).lift (ker ((g ≫ h) ≫ β) ≫ g ≫ h) ((Category.assoc _ (g ≫ h) β).symm ▸ (exact_ker _).null)
  have z := ((K.congr (Preadditive.sub_comp _ (w ≫ Cx.ker β) (toMappingCone h) ▸ null_comp e (toMappingCone h))).ge.trans (by simpa using K.le_right (_ ≫ g) (h ≫ toMappingCone h))).trans (of_null K (exact_cokernel₂ h).null).le
  rw [Category.assoc w] at z
  linarith [K.kernel (f := g ≫ h) (g := β) (exact_ker _), K.congr e, K.frobenius w (ker β) (toMappingCone h), K.exact (exact_ker β)]

end Langton

namespace Forms
open GaussianFoundations GaussianFoundations.Laurent
open Langton (cells arrow mat_arrow Lines)

variable {m : ℕ} [NeZero m] {A B : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Spanning A] [Ring B] [Sited B] [Filtered B] [Space B m]
  {u W : Width} {ε : ℝ}

abbrev jointly {ι : Type} [Fintype ι] (u r : A) (s : ι → A) (v T : Width) : ℝ :=
  ℓ.len (Sum.elim (fun _ => v) fun _ : Unit => T) (fromBlocks (of fun _ : Unit => s) (of fun _ _ => u) 0 (of fun (_ : Unit) _ => r))

def Kills {ι : Type} [Fintype ι] (u r : A) (ε a : ℝ) (W w : Width) (s : ι → A) : Prop := ∀ v, jointly u r s v (v + w - dg ε) ≤ vol m (v + w) + a * vol m (v + W)

theorem Kills.map {ι κ : Type} [Fintype ι] [Fintype κ] {u r τ σ : A} {a w} {s : ι → A} (h : Kills u r ε a W w s) (c : κ → ι → A) (mem : ∀ k i, c k i ∈ form 0) (n : σ ∈ form 0)
    (e : τ * (u * σ) = u ∧ τ * (r * σ) = r) : Kills u r ε a W w (τ * s ⬝ᵥ c ·) := fun v => (h v).trans' <|
  ℓ.le (.diagonal fun _ => τ) (fromBlocks (of c)ᵀ 0 0 (of fun _ _ => σ)) (.blocks (fun _ _ => widen (mem ..)) .zero .zero fun _ _ => widen n)
    (by ext (_ | _) (_ | _) <;> rw [diagonal_mul] <;> simp [mul_apply, dotProduct, e])

def Offers (u r : A) (ε a : ℝ) (W w : Width) (x : ℝ) : Prop := ∀ S : Set Site, S.Countable → ∀ η ∈ Set.Ioc 0 1, ∃ q : (R A)ˣ, Lies Sᶜ q ∧
  Gives q (w + dg η) (dg η) (vol m w - η) ∧ ∃ (N : ℕ) (s : Fin N → A), (∀ i, s i ∈ sec q (w + dg η)) ∧ x ≤ ℓ.row (dg η) s ∧ Kills u r ε a W (w + dg η) s

theorem Offers.exists_dense {u r : A} {a w x} {S : Set Site} (h : Offers u r ε a W w x) (p : ∀ k, 0 < w k) (z : 0 < ε) (c : S.Countable) :
    ∃ q, Lies Sᶜ q ∧ Dense q w ∧ ∃ (N : ℕ) (s : Fin N → A), (∀ i, s i ∈ sec q w) ∧ x - ε ≤ ℓ.row (dg ε) s ∧ Kills u r ε a W w s := by
  choose! q o g k using fun η (p : η > 0) => h S c (min η 1) (by simpa)
  obtain ⟨N, few⟩ := exists_const_combinations_row_le A (dg (ε / 2)) (w + dg 1) (v := dg (ε / 2)) (fun _ => half_pos z) z
  have : ∀ᶠ η in 𝓝[>] 0, ∃ s : Fin N → sec (q η) (w + dg η), x - ε ≤ ℓ.row (dg ε) (s · |>.1) ∧ Kills u r ε a W (w + dg η) (s · |>.1) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (half_pos z)] with η ⟨n, e⟩ ⟨_, _⟩
    obtain ⟨_, s, hs, l, k⟩ := min_eq_left e.le ▸ k η n
    obtain ⟨c, hc, i⟩ := few fun i => ⟨(hs i).1, widen (hs i).2⟩
    exact ⟨fun l => ⟨_, dot_sec hs (hc l)⟩, (sub_le_iff_le_add.2 (l.trans ((ℓ.row_mono s).trans i))).trans (ℓ.row_mono _),
      by simpa using k.map (τ := 1) c (const_form <| hc · ·) Filtered.one_mem (by simp)⟩
  obtain ⟨s, h⟩ := Filter.skolem.1 this
  obtain ⟨V, nef, mem⟩ := exists_width (of fun _ : Unit => ![u, r])
  let M (s : Fin N → A) := fromBlocks (of fun _ : Unit => s) (of fun _ (_ : Unit) => u) 0 (of fun (_ : Unit) _ => r)
  refine (lim (A := A)).eventually_const.1 ?_
  filter_upwards [Lim.unit_lies o, Lim.gives p <| Eventually.mono (Ioo_mem_nhdsGT one_pos) fun η h => by simpa only [min_eq_left h.2.le] using g η h.1,
    eventually_all.2 fun i => Lim.sec fun η _ => (s η i).2, Lim.len (x := fun η => of fun (_ : Unit) i => (s η i).1) (fun η _ _ i => (s η i).2.2) fun _ => dg ε,
    Lim.closed (l := lim) (P := fun Λ v => ℓ.len (Sum.elim (fun _ => v) fun _ => v + w - dg ε) (M fun i => limForm Λ (s · i)) ≤ vol m (v + w) + a * vol m (v + W)) (fun v => by
      filter_upwards [Lim.len (w := dg V ⊔ w) (x := fun η => M (s η ·)) (fun η n => by
        have k i := Lim.wide (widen (mem () i) (le_sup_left (b := w))) n
        rintro (_ | _) (i | _); exacts [widen (s η i).2.2 (by simp), k 0, zero_mem _, k 1]) (Sum.elim (fun _ => v) fun _ => v + w - dg ε),
        Lim.form_const r, Lim.form_const u, Lim.form_const (0 : A)] with Λ i j k l
      convert i.below (h.mp <| Lim.pos fun η n h => (h.2 v).trans' (ℓ.mono _ (Sum.rec (fun _ => le_rfl) fun _ => by widths))) using 2
      · ext (_ | _) (_ | _) <;> simp [M, j, k, l]
      · simp) fun _ => isClosed_le ((ℓ.continuous _).comp (continuous_pi (by rintro (_ | _) <;> dsimp <;> fun_prop))) (by fun_prop)] with Λ o d i j k
  exact ⟨_, o, d, N, _, i, j.above (h.mono fun _ h => h.1), k⟩

theorem exists_presentation {w : Bool → Width} {y r : A} {a} {x : Bool → ℝ} (h : ∀ j, Offers y r ε a W (w j) (x j)) (p : ∀ j k, 0 < w j k) (z : 0 < ε) (u) :
    ∃ (N : {L // 1 ∈ (placed A).bundles.Hom L L}) (L : Bool → {L // 1 ∈ (placed A).bundles.Hom L L}) (n : Bool → ℕ) (s : ∀ j, Fin (n j) → A), Line.width N.1 = u ∧
      ∀ j, Line.width (L j).1 = u - w j ∧ (∀ i, s j i ∈ Line.Hom (L j).1 N.1) ∧ x j - ε ≤ ℓ.row (dg ε) (s j) ∧ Kills y r ε a W (w j) (s j) := by
  obtain ⟨S, c, on⟩ := exists_lies (y, r)
  obtain ⟨n, off, line⟩ := exists_line_off A u c
  obtain ⟨N, good, rfl, rfl, -⟩ := Line.exists_good line off
  suffices ∀ j, ∃ (L : {L // 1 ∈ (placed A).bundles.Hom L L}) (n : ℕ) (s : Fin n → A), Line.width L.1 = N.width - w j ∧ (∀ i, s i ∈ Line.Hom L.1 N) ∧
      x j - ε ≤ ℓ.row (dg ε) s ∧ Kills y r ε a W (w j) s by
    choose L n s h using this; exact ⟨⟨N, Line.one_mem.2 good⟩, L, n, s, rfl, h⟩
  intro j
  obtain ⟨q, o, dense, n, s, hs, l, kills⟩ := (h j).exists_dense (p j) z c
  obtain ⟨T, d, lies⟩ := exists_lies (q, s)
  obtain ⟨e, far, he⟩ := exists_line_off A (N.width - w j) (c.union d)
  rw [lies_prod] at lies on
  obtain ⟨τ, hτ, σ, hσ, one, inv⟩ := IsLine.iso (by simpa using he.mul dense.isLine (far.apart lies.1 (by grind))) line
  obtain ⟨g, fix, free⟩ := (lies_prod.2 ⟨(lies_prod.2 ⟨far.mono (T := Sᶜ) (by simp), o⟩).of (y := e * q) (by simp +contextual [smul_mul']), off⟩).exists_copy c (Nominal.lies τ)
  obtain ⟨L, ok, rfl, width, -⟩ := Line.exists_good he far
  rw [Prod.smul_mk, Prod.mk.injEq] at fix
  refine ⟨⟨L, Line.one_mem.2 ok⟩, n, (g • τ * s ·), width, fun i => ⟨⟨mul_ratio (by simpa only [fix] using smul_ratio g hτ.1)
    (by simpa using twist_ratio (hs i).1 (lies.2.apply i) (far.mono (by simp))), mul_form (smul_form g hτ.2) (hs i).2 (by simp [width])⟩, fun _ => ⟨ok, good⟩⟩,
    l.trans (ℓ.le_left (of fun _ _ => g • σ) (by ext; simp [mul_apply, ← mul_assoc, ← smul_mul', inv])), ?_⟩
  simpa using kills.map (τ := g • τ) (Pi.single · 1) (fun _ _ => by rw [Pi.single_apply]; split <;> simp [Filtered.one_mem]) (smul_form g hσ)
    (by simp [← (commute_of on.1 free).left_comm, ← (commute_of on.2 free).left_comm, ← smul_mul', one])

theorem Factor.ranks_eq (P : Factor A B) {α β : Type} [Fintype α] [Fintype β] {F G : Cx (plain B).bundles} [Unique F.ι] [Unique G.ι] {f : F ⟶ G} {r : B} {v w} (a : F.Pure (v - w) 0)
    (b : G.Pure (v + W - w) 0) (nef : 0 ≤ v ∧ 0 ≤ W) (e : ∀ i j, mat f i j = r) {s : α → Width} {t : β → Width} (p : 0 ≤ s ∧ 0 ≤ t) {x : α → β → B}
    (mem : ∀ i j, x i j ∈ form (t j - s i)) {S : Set Site} (on : Lies S r) (off : Lies Sᶜ x) :
    (P.theory.twist 0 w).ρ (f ⊡ arrow (𝔉 := (plain B).bundles) s t x) = ℓ.len (v + s ·) (of fun j i => x i j * r) := by
  have width {𝔉 : Bundles (Fin 2)} {F : Cx 𝔉} {v} (a : F.Pure (v - w) 0) {α : Type} [Fintype α] (s : α → Width) i :
      (F ⊠ cells _ s).deg i = 0 ∧ 𝔉.width ((F ⊠ cells _ s).line i) + w = v + s i.2 := by simp [a.deg, a.width]; abel
  obtain ⟨U, l, c, on⟩ := on.exists_countable
  obtain ⟨V, k, d, off⟩ := off.exists_countable
  obtain ⟨g, place⟩ := exists_place c d (disjoint_compl_right.mono l k)
  have mul (𝔉 : Bundles (Fin 2)) := smul_mul' (N := 𝔉.R) g
  obtain ⟨π, eq⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => g.eventually_act (left.act r * right.act (x i j))).exists
  rw [P.twist_ρ _ (fun i => (width a s i).imp_right fun e => (add_nonneg nef.1 (p.1 _)).trans e.ge)
    fun i => (width b t i).imp_right fun e => (add_nonneg (add_nonneg nef.1 nef.2) (p.2 _)).trans e.ge, ← len_smul π]
  refine ℓ.reindex (.uniqueProd ..) (.uniqueProd ..) (fun j i => .symm <| .trans ?_ <| (eq i.2 j.2).symm.trans <| (mul (plain B).bundles _ _).trans
    ((congrArg₂ (fun a b : B => a * b) (place.1 on) (place.2 ((off.apply _).apply _))).trans (commute_of (on.mono l) (((off.apply _).apply _).mono k)))) (width a s · |>.2)
  exact congrArg₂ (fun a b : B => π • (left.act a * right.act b)) (e ..) (mat_arrow (mem_plain <| mem · ·) ..)

theorem Factor.exists_near (P : Factor A B) {N : {L // 1 ∈ (placed A).bundles.Hom L L}} {y r : B} {V} (width : Line.width N.1 = u + dg ε) (z : 0 ≤ ε) (nef : 0 ≤ V)
    (hy : y ∈ form (dg ε)) (hr : r ∈ form V) : letI β := Langton.arrow₁ (𝔉 := (plain B).bundles) u (u + V) r
    ∃ f : cells _ (fun _ : Unit => u) ⟶ P.embedding.obj (free N Unit 0), ∀ x, 0 ≤ u + x → letI K := P.theory.twist 0 x
      K.h (P.embedding.obj (free N Unit 0)) = vol m (u + x + dg ε) ∧ vol m (u + x) * γ y ≤ K.ρ f ∧ K.ρ β = ℓ.row (u + x) (fun _ : Unit => r) ∧
        ∀ {L n} (g : free L (Fin n) 0 ⟶ free N Unit 0), 0 ≤ Line.width L.1 + x →
          K.ρ (P.embedding.map g ≫ Langton.push f β) + K.ρ f ≤ jointly y r (P.π <| mat g () ·) (Line.width L.1 + x) (u + x) := by
  refine ⟨hom (of fun _ _ => y) (fun _ _ => ⟨widen hy (by rw [width_plain]; exact (sub_eq_of_eq_add' width).ge), fun _ => rfl⟩) (by simp), fun x o => ?_⟩
  have cell {u} (h : 0 ≤ u + x) (_ : Unit) := And.intro (Eq.refl (0 : ℤ)) (h.trans (congrArg (· + x) (width_plain (B := B) u)).ge)
  have eq : Line.width N.1 + x = u + x + dg ε := by rw [width, add_right_comm]
  have top (_ : Unit) := And.intro (Eq.refl (0 : ℤ)) ((add_nonneg o fun _ => z).trans eq.ge)
  have far := cell (add_right_comm u x V ▸ add_nonneg o nef)
  refine ⟨(P.twist_ρ _ top top).trans ((ℓ.unit (A := B) _).trans (congrArg _ eq)), (Space.le_row ..).trans ?_, (P.cells_ρ _ (fun _ => o) fun _ => add_right_comm u x V ▸ add_nonneg o nef).trans
    (congrArg _ (mat_plain hr)), fun g p => (Langton.push_le ..).trans ?_⟩
  · rw [P.twist_ρ _ (cell o) top]; exact ℓ.mono _ fun _ => (congrArg (· + x) (width_plain u)).ge
  refine (P.twist_ρ _ (by exact Sum.rec (fun _ => ⟨rfl, p⟩) (cell o)) (by exact Sum.rec top far)).trans_le ?_
  exact (ℓ.sub id id (by rintro (i | i) (j | j); exacts [rfl, rfl, rfl, congr($(mat_plain (u := u) (v := u + V) hr) i j).symm])
    (Sum.rec (fun _ => le_rfl) fun _ => (congrArg (· + x) (width_plain u)).le))

theorem Factor.nearly (P : Factor A B) {N} {L : Bool → {L // 1 ∈ (placed A).bundles.Hom L L}} {n : Bool → ℕ} (f : ∀ j, free (L j) (Fin (n j)) 0 ⟶ free N Unit 0) {y r : B}
    {V R e} {w : Bool → Width} (top : Line.width N.1 = u + dg ε) (width : ∀ j, Line.width (L j).1 = u + dg ε - w j) (z : 0 ≤ ε) (nef : 0 ≤ V) (hy : y ∈ form (dg ε))
    (hr : r ∈ form V) (l : ∀ j, w j ∈ Set.Icc 0 u) (le : u ≤ R) (p) (big : vol m (w p) - (ℓ.row (w p) fun _ : Unit => r) - e ≤ ℓ.row (dg ε) (P.π <| mat (f p) () ·))
    (small : ∀ T ∈ Set.Icc 0 R, vol m (T + dg ε) - vol m T * γ y ≤ e ∧ ∀ j, jointly y r (P.π <| mat (f j) () ·) (T + dg ε - w j) T ≤ vol m (T + dg ε) + e) :
    letI β := Langton.arrow₁ (𝔉 := (plain B).bundles) u (u + V) r; letI h := P.embedding.map (desc (f true) (f false)); letI K := P.theory.twist 0
    ∃ g, (∀ x ≥ 0, u + x ≤ R → (K x).ρ (h ≫ Langton.push g β) ≤ 4 * e) ∧ (K (w p - u)).ρ (Cx.ker (Langton.push g β) ≫ toMappingCone h) ≤ 5 * e ∧
      ∀ x, u + x ∈ Set.Icc 0 R → (K x).h (cells _ fun _ : Unit => u) + (K x).h (P.embedding.obj (free N Unit 0)) - 2 * (K x).ρ g ≤ 2 * e := by
  obtain ⟨g, h⟩ := P.exists_near top z nef hy hr
  generalize Langton.arrow₁ (𝔉 := (plain B).bundles) u (u + V) r = β at *
  have source j x : Line.width (L j).1 + x = u + x + dg ε - w j := by rw [width]; abel
  have cell x (o : 0 ≤ u + x) := (P.cells_h fun _ : Unit => o).trans (Fintype.sum_unique _)
  refine ⟨g, fun x o k => ?_, ?_, fun x k => ?_⟩
  · have pos := add_nonneg ((l p).1.trans (l p).2) o
    obtain ⟨-, i, -, h⟩ := h x pos
    obtain ⟨a, b⟩ := small _ ⟨pos, k⟩
    replace h j := (source j x ▸ h (f j) fun s => by have := (l j).2 s; have := o s; rw [source]; dsimp at *; linarith).trans (b j)
    have := (P.theory.twist 0 x).like (f := P.embedding.map (desc (f true) (f false)) ≫ Langton.push g β) (g := desc (P.embedding.map (f true)) (P.embedding.map (f false)) ≫ Langton.push g β)
      (P.embedding.sumLike ..) { e := .refl _, line _ := rfl, deg _ := rfl, d _ _ := rfl } (by rintro _ (_ | _) <;> rfl)
    linarith [h true, h false, desc_comp _ _ (Langton.push g β) ▸ (P.theory.twist 0 x).desc_le (P.embedding.map (f true) ≫ Langton.push g β) (P.embedding.map (f false) ≫ Langton.push g β)]
  · have eq : u + (w p - u) = w p := add_sub_cancel ..
    have o := (l p).1.trans eq.ge
    have bot : Line.width (L p).1 + (w p - u) = dg ε := by rw [source, eq, add_sub_cancel_left]
    obtain ⟨i, j, k, h⟩ := h _ o
    obtain ⟨a, b⟩ := small _ ⟨(l p).1, (l p).2.trans le⟩
    have o' : 0 ≤ Line.width (L p).1 + (w p - u) := bot ▸ fun _ => z
    replace h := h (f p) o'; replace b := b p; replace cell := cell _ o
    have s : _ = ℓ.row (Line.width (L p).1 + (w p - u)) (P.π <| mat (f p) () ·) := P.twist_ρ (P.embedding.map (f p)) (w := w p - u) (fun _ => ⟨rfl, o'⟩) fun _ =>
      ⟨rfl, show 0 ≤ Line.width N.1 + _ by rw [top, add_right_comm]; exact add_nonneg o fun _ => z⟩
    simp only [eq, bot, add_sub_cancel_left] at i j k h b cell s
    set K := P.theory.twist 0 (w p - u)
    obtain ⟨t, e⟩ : ∃ t, t ≫ desc (f true) (f false) = f p := by cases p; exacts [⟨lift 0 (𝟙 _), by simp⟩, ⟨lift (𝟙 _) 0, by simp⟩]
    grw [Langton.exchange K (P.embedding.map t), show P.embedding.map t ≫ P.embedding.map (desc (f true) (f false)) = P.embedding.map (f p) from e ▸ Cx.hom_ext Matrix.map_mul.symm]
    linarith [Langton.le_push K g β, K.le_right g (Langton.push g β), vol_mono (m := m) (w := w p) (w' := w p + dg ε) (by widths),
      mul_le_of_le_one_right (vol_nonneg m (w p)) (γ_le y)]
  obtain ⟨i, j, -⟩ := h x k.1
  linarith [cell x k.1, (small _ k).1, vol_mono (m := m) (w := u + x) (w' := u + x + dg ε) (by widths)]

end Forms
end SteinbergForms.Canonical
