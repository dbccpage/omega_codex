import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.BlockTuple
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.RowExtension

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)

local notation "I" => ℕ × ℕ × ℕ

variable {B : Ground} {P ρ α β γ : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H}
  {a b : Deg H} {s t : Y.Ring}

theorem move_congr {K : Type} [OpField K] {x : K} {T} {J J' : Site ↪ Site} (l : Lies T x) (e : ∀ t ∈ T, J t = J' t) : QuaternionForms.move J x = QuaternionForms.move J' x :=
  let ⟨_, sub, c, l⟩ := l.exists_countable; let ⟨_, k⟩ := Site.exists_extend c J.injective.injOn
  (move_eq J l k).trans (move_eq J' l fun t m => (k t m).trans (e t (sub m))).symm

theorem move_move {K : Type} [OpField K] (J J' : Site ↪ Site) (x : K) : QuaternionForms.move J' (QuaternionForms.move J x) = QuaternionForms.move (J.trans J') x := by
  obtain ⟨U, c, l⟩ := exists_lies x
  obtain ⟨⟨f, a⟩, g, b⟩ := And.intro (Site.exists_extend c J.injective.injOn) (Site.exists_extend (c.image J) J'.injective.injOn)
  rw [move_eq J' (lies_move J l) b, move_eq J l a, move_eq (g := g * f) _ l fun t m => by simp [a t m, b _ ⟨t, m, rfl⟩], mul_smul]

theorem exists_back (J : Site ↪ Site) : ∃ K : Site ↪ Site, (∀ s, K (J s) = even s) ∧ ∀ t, (¬∃ s, J s = t) → K t = odd t := by
  obtain ⟨K, a, b⟩ : ∃ K : Site → Site, (∀ s, K (J s) = even s) ∧ ∀ t, (¬∃ s, J s = t) → K t = odd t := ⟨_, J.injective.extend_apply even odd, Function.extend_apply' _ _⟩
  refine ⟨⟨K, fun s t => ?_⟩, a, b⟩
  obtain ⟨s, rfl⟩ | x := em (∃ u, J u = s) <;> obtain ⟨t, rfl⟩ | y := em (∃ u, J u = t)
  exacts [by simp [a], by simp [a, b _ y], by simp [a, b _ x], by simp [b _ x, b _ y]]

namespace Inner
variable (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ)

structure IsBased (f : Y.C →ₒ B.E) : Prop where
  mem (x : Y.C) : f x ∈ B.consts
  same (x : I → Y.C) : A.ι (R.κ (R.j (mk₃ x))) = UltraPower.mk tripleUltrafilter (f <| x ·)
  range : ∃ (C : Type) (_ : OpField C) (g : C →ₒ B.E), B.consts = g.toRingHom.range
  conj {ι ν : Type} [Finite ι] [Finite ν] {a b : ι → Deg H} {s : ι → I → Y.Ring} (u : ν → I → B.E) : (∀ i, Joins (a i) (b i) (s i)) → (∀ l q, u l q ∈ B.consts ∧ Lies B.rowsᶜ (u l q)) →
    ∃ (θ : (B.seqs I)ˣ) (y : ν → I → Y.C), (∀ q, θ.1.1 q ∈ B.consts ∧ θ⁻¹.1.1 q ∈ B.consts) ∧ (∀ i k l, Commute (UltraPower.mk tripleUltrafilter θ.1.1) (A.ι (R.act (a i) (b i) (s i) k l))) ∧
      ∀ l, UltraPower.mk tripleUltrafilter θ.1.1 * UltraPower.mk tripleUltrafilter (u l) = UltraPower.mk tripleUltrafilter (f <| QuaternionForms.move R.site <| y l ·) * UltraPower.mk tripleUltrafilter θ.1.1

def hide {K : Type} [OpField K] : K →+* K := moveHom (exists_back (R.site.trans even)).choose

abbrev cone : Weak.Cone (Op (c.Λ m).L) Y R.n where
  act a b s := (R.on c m a b fun _ => s).map R.hide
  add p q k l := (congrArg (Matrix.map · _) (R.on_add h c m ⟨p, q, fun _ => k⟩ ⟨p, q, fun _ => l⟩)).trans (Matrix.map_add _ (map_add R.hide) ..)
  mul p q r k l := Matrix.map_mul.symm.trans (congrArg (Matrix.map · _) (R.on_mul h c m ⟨p, q, fun _ => k⟩ ⟨q, r, fun _ => l⟩))

abbrev module := (R.cone h c m).module

theorem reach_module (p : Joins a b fun _ => s) : reach (R.module h c m) a b s = Mx.rk (R.on c m a b fun _ => s) :=
  ((R.cone h c m).reach_eq p.1 p.2 (p.3 0)).trans (Weak.Action.rk_map ..)

theorem dim_module (p : Grand.Limit.IsConvex a.1) : dim (R.module h c m) a = Mx.rk (R.act a a 1) := by
  choose x _ e using fun i j => R.one i j p
  rw [← reach_one, R.reach_module h c m (s := 1) (.one p), on, ← show (Matrix.of x).map R.κ.toRingHom = R.act a a 1 from Matrix.ext e,
    ← show (Matrix.of x).map R.κ.toRingHom = R.act a a fun _ => 1 from Matrix.ext e, Weak.Action.rk_map]
  exact Weak.Action.rk_map ((h.loc c m).comp ((A.ι.comp R.κ).toRingHom.codRestrict _ fun x => R.isLocal_κ h ⟨x, rfl⟩)) (.of x)

variable {R}

theorem IsThick.module (t : R.IsThick) {e} (g : Weak.ample H e) : Weak.IsThick (R.module h c m) e := fun ε z => by
  filter_upwards [t c e ε z, (Weak.ample H).down g, self_mem_nhdsWithin] with θ k low (l : 0 < θ) a b s o q n u
  have ca : Grand.Limit.IsConvex a.1 := Weak.isConvex_of_ample (o.elim (· ▸ g) fun o => eq_sub_of_add_eq (q.symm.trans o) ▸ low)
  have J : Joins a b fun _ => s := ⟨ca, isConvex_add ca l.le q, fun _ => q ▸ mem_step n a⟩
  rw [R.dim_module h c m J.1, R.dim_module h c m J.2, R.reach_module h c m J]
  exact k m a b _ o q J (u.map (Y.seq.comp (Pi.constRingHom ..)))

include h in
theorem Acts.on {f x} {s t : I → Y.Ring} (k : R.Acts f x) (l : B.IsLocal (A.ι (QuaternionForms.move R.site x))) (p : Joins a b s) (q : Joins a b t) (e : f * Y.seq s = Y.seq t) :
    c.loc m (A.ι (QuaternionForms.move R.site x)) • R.on c m a b s = R.on c m a b t := by
  rw [Inner.on, Inner.on, ← k p q e]
  exact Matrix.ext fun i j => (_root_.map_mul (h.loc c m) ⟨_, l⟩ ⟨_, R.isLocal p i j⟩).symm.trans (congrArg (c.loc m) (_root_.map_mul A.ι ..).symm)

namespace Folding
variable (F : R.Folding deg) {S : Matrix ρ ρ Y.Ring} (mem : ∀ i j, S i j ∈ Y.all.sec ↑(deg i - deg j))

local notation "𝐊" => Op (Values.L (Ground.Cell.Λ c m))

abbrev steady : blocks Y deg := ⟨.of fun i j _ => S i j, fun i j _ => mem i j⟩

theorem exists_matrices : ∃ (U : Matrix Unit _ 𝐊) (V : Matrix _ Unit 𝐊), V = (c.mat m F.V).map R.hide ∧ U * V = 1 ∧ V * U = (c.mat m (R.block deg 1)).map R.hide ∧
    ∀ s, R.hide (F.on h c m s) = (U * (c.mat m (R.block deg s)).map R.hide * V) () () := by
  have mul {α β γ : Type} [Fintype β] {x : Matrix α β (Op A.L)} {y : Matrix β γ (Op A.L)} (p : ∀ i j, B.IsLocal (A.ι (x i j))) (q : ∀ i j, B.IsLocal (A.ι (y i j))) :
      (c.mat m x).map R.hide * (c.mat m y).map R.hide = (c.mat m (x * y)).map R.hide := by rw [← Matrix.map_mul, h.mat_mul c m p q]
  have u i p : B.IsLocal (A.ι (F.U i p)) := R.isLocal_κ h (F.const p).1
  have v p i : B.IsLocal (A.ι (F.V p i)) := R.isLocal_κ h (F.const p).2
  refine ⟨_, _, rfl, (mul u v).trans (Matrix.ext fun _ _ => ?_), by rw [mul v u, F.VU], fun s => ?_⟩
  · rw [F.UV]; exact (congrArg R.hide ((congrArg (c.loc m) (_root_.map_one A.ι)).trans (h.loc c m).map_one)).trans R.hide.map_one
  have w p q : B.IsLocal (A.ι (R.block deg s p q)) := R.isLocal ⟨F.isConvex _, F.isConvex _, s.2 p.1 q.1⟩ _ _
  rw [mul u w, mul (x := F.U * R.block deg s) (fun i q => show _ ∈ h.ring.comap A.ι.toRingHom from sum_mem fun p _ => mul_mem (u i p) (w p q)) v]; rfl

theorem exists_equiv : ∃ Φ : (∀ i, (R.cone h c m).Row (deg i)) ≃ₗ[𝐊ᵐᵒᵖ] 𝐊,
    (∀ v i k, (R.cone h c m).val (F.isConvex i) (v i) k = (c.mat m F.V).map R.hide ⟨i, k⟩ () * Φ v) ∧ ∀ (S : Matrix ρ ρ Y.Ring) (mem : ∀ i j, S i j ∈ Y.all.sec ↑(deg i - deg j)) v,
    Φ (fun i => ∑ j, (R.cone h c m).step (mem i j) (v j)) = R.hide (F.on h c m (steady mem)) * Φ v := by
  obtain ⟨U', V', same, uv, vu, fold⟩ := F.exists_matrices h c m
  obtain ⟨W, val⟩ : ∃ W : Matrix ρ ρ (I → Y.Ring) → _, ∀ s, (c.mat m (R.block deg s)).map R.hide = W s := ⟨_, fun _ => rfl⟩
  have blk (S : Matrix ρ ρ Y.Ring) w i : (fun u => (W (.of fun i j _ => S i j) *ᵥ w) ⟨i, u⟩) = ∑ j, (R.cone h c m).act _ _ (S i j) *ᵥ fun u => w ⟨j, u⟩ := by
    rw [← val]; exact funext fun u => by rw [Finset.sum_apply]; exact Fintype.sum_sigma _
  have one w i : (fun u => (W 1 *ᵥ w) ⟨i, u⟩) = (R.cone h c m).act _ _ 1 *ᵥ fun u => w ⟨i, u⟩ := by
    rw [← show (Matrix.of fun i j (_ : I) => (1 : Matrix ρ ρ Y.Ring) i j) = 1 from (Pi.constRingHom I Y.Ring).mapMatrix.map_one, blk, Fintype.sum_eq_single i fun j n => ?_, one_apply_eq]
    have := (R.cone h c m).add (F.isConvex j) (F.isConvex i) (zero_mem _) (zero_mem _)
    rw [add_zero, left_eq_add] at this; rw [one_apply_ne' n, this, zero_mulVec]
  simp only [val] at vu fold
  let pack : (∀ i, (R.cone h c m).Row (deg i)) →ₗ[𝐊ᵐᵒᵖ] (Σ i, Fin (R.n (deg i))) → 𝐊 := .pi fun p => .proj p.2 ∘ₗ (R.cone h c m).val (F.isConvex p.1) ∘ₗ .proj p.1
  have back v : V' *ᵥ U' *ᵥ pack v = pack v := funext fun p => by
    rw [mulVec_mulVec, vu]
    exact congrFun ((one _ p.1).trans (((R.cone h c m).val_step (F.isConvex _) (F.isConvex _) (Y.all.one_mem_sub _) (v p.1)).symm.trans (Weak.Cone.val_eq ..))) p.2
  refine ⟨.ofBijective (.proj () ∘ₗ Mx.lin U' ∘ₗ pack) ⟨fun v w e => funext fun i => (R.cone h c m).val_injective (F.isConvex i) (funext fun u =>
    congrFun ((back v).symm.trans ((congrArg _ (funext fun _ => e)).trans (back w))) ⟨i, u⟩), fun x => ?_⟩,
    fun v i k => (congrFun (back v) ⟨i, k⟩).symm.trans (by rw [mulVec, dotProduct, Fintype.sum_unique, ← same]; rfl), fun S mem v => ?_⟩
  · choose v e using fun i => ((R.cone h c m).range_val (F.isConvex i)).ge ⟨_, (one (V' *ᵥ fun _ => x) i).symm⟩
    refine ⟨v, show (U' *ᵥ pack v) () = x from ?_⟩
    rw [show pack v = W 1 *ᵥ V' *ᵥ fun _ => x from funext fun p => congrFun (e p.1) p.2, ← vu]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, uv, Matrix.one_mul, one_mulVec]
  change (U' *ᵥ pack _) () = _ * (U' *ᵥ pack v) ()
  rw [show (pack fun i => ∑ j, (R.cone h c m).step (mem i j) (v j)) = W (steady mem).1 *ᵥ pack v from funext fun p => congrFun
    ((map_sum ((R.cone h c m).val _) ..).trans ((sum_congr rfl fun j _ => (R.cone h c m).val_step (F.isConvex j) ..).trans (blk S (pack v) p.1).symm)) p.2, fold]
  nth_rw 1 [← back v]
  rw [mulVec_mulVec, mulVec_mulVec, mulVec, dotProduct, Fintype.sum_unique]

def equiv := (F.exists_equiv h c m).choose

theorem equiv_step (v) : F.equiv h c m (fun i => ∑ j, (R.cone h c m).step (mem i j) (v j)) = R.hide (F.on h c m (steady mem)) * F.equiv h c m v := (F.exists_equiv h c m).choose_spec.2 S mem v

variable (R) in
theorem exists_moveHom_loc_smul_eq {ι : Type} [Countable ι] {T : Set Site} {x : ι → Op A.L} (few : T.Countable) (out : Disjoint B.rows T) (loc : ∀ i, B.IsLocal (A.ι (x i))) :
    ∃ (g : 𝔖) (J : Site ↪ Site), (∀ t ∈ B.rows, g t = t) ∧ (∀ i, Lies Tᶜ (g • x i)) ∧ ∀ (c : B.Cell tripleUltrafilter) m,
      (∀ e : Op (c.Λ m).L, Lies (.range odd ∪ even '' (B.rows ∪ T)) e → moveHom J e = od e) ∧ ∀ i, moveHom J (c.loc m (A.ι (g • x i))) = R.hide (c.loc m (A.ι (x i))) := by
  obtain ⟨back, rest⟩ := (exists_back (R.site.trans even)).choose_spec
  have fix (g : 𝔖) t (m : t ∈ B.rows) : g.viaEmbedding R.site t = t := g.viaEmbedding_apply_of_notMem _ t fun n => R.range_site.le n m
  obtain ⟨V, v, l⟩ : ∃ V : Set Site, V.Countable ∧ Lies (B.rows ∪ R.site '' V) x := let ⟨_, v, l⟩ := exists_lies x
    ⟨_, v.preimage R.site.injective, l.mono (by rw [Set.image_preimage_eq_inter_range, R.range_site]; exact fun t m => (em _).imp_right (⟨m, ·⟩))⟩
  obtain ⟨g, far⟩ := Site.exists_disjoint v (few.preimage R.site.injective)
  obtain ⟨J, one, two⟩ : ∃ J : Site ↪ Site, (∀ t ∈ V, J (even (R.site (g t))) = even t) ∧ ∀ u, (¬∃ t : V, even (R.site (g t)) = u) → J u = odd u := by
    have inj : Function.Injective fun t : V => even (R.site (g t)) := fun _ _ => by simp [Subtype.ext_iff]
    obtain ⟨K, a, b⟩ : ∃ K : Site → Site, (∀ t : V, K (even (R.site (g t))) = even t) ∧ ∀ u, (¬∃ t : V, even (R.site (g t)) = u) → K u = odd u :=
      ⟨_, inj.extend_apply (even ·.1) odd, Function.extend_apply' _ _⟩
    refine ⟨⟨K, fun s t => ?_⟩, fun t m => a ⟨t, m⟩, b⟩
    obtain ⟨s, rfl⟩ | x := em (∃ u : V, even (R.site (g u)) = s) <;> obtain ⟨t, rfl⟩ | y := em (∃ u : V, even (R.site (g u)) = t)
    exacts [by simp [a], by simp [a, b _ y], by simp [a, b _ x], by simp [b _ x, b _ y]]
  have off t (m : t ∈ B.rows) u : R.site u ≠ t := fun n => R.range_site.le ⟨u, n⟩ m
  refine ⟨_, J, fix g, fun i => ((l.apply i).image _).mono ?_, fun c m => ⟨fun e o => move_congr o ?_, fun i => ?_⟩⟩
  · rintro _ ⟨t, n | ⟨t, n, rfl⟩, rfl⟩
    exacts [(fix g t n).symm ▸ Set.disjoint_left.1 out n, by rw [Equiv.Perm.viaEmbedding_apply]; exact far.subset_compl_left ⟨t, n, rfl⟩]
  · rintro _ (⟨t, rfl⟩ | ⟨t, n, rfl⟩)
    exacts [two _ (by simp), two _ fun ⟨u, q⟩ => n.elim (off t · _ (even.injective q)) fun n => Set.disjoint_left.1 far (show R.site (g u) ∈ T from even.injective q ▸ n) ⟨u, u.2, rfl⟩]
  have on : Lies (.range odd ∪ even '' (B.rows ∪ R.site '' V)) (c.loc m (A.ι (x i))) := Weak.lies_of_spare ((B.countable.mono Set.subset_union_left).union (v.image _)) fun g f =>
    ((loc i).loc_smul g).symm.trans (congrArg (c.loc m) ((A.ι.lies_iff.2 (l.apply i)).fixed f))
  rw [_root_.map_smul, (loc i).loc_smul]
  refine (congrArg _ (move_eq (spare (g.viaEmbedding R.site)).toEmbedding on fun _ _ => rfl).symm).trans ((move_move ..).trans (move_congr on ?_))
  · rintro _ (⟨t, rfl⟩ | ⟨t, n | ⟨t, n, rfl⟩, rfl⟩)
    exacts [.trans (by simpa using two (odd t) (by simp)) (rest _ (by simp)).symm, .trans (by simpa [fix g t n] using two (even t) (by simp [off t n])) (rest _ (by simp [off t n])).symm,
      .trans (by simpa [Equiv.Perm.viaEmbedding_apply] using one t n) (back t).symm]

theorem exists_proj {L : Lin} [Tensor L] [Complete L] [Products L] {T : Set Site} {Z : L.Sub Unit} (o : On (.range odd ∪ T) Z) : ∃ e : Op L, e * e = e ∧ e.range = Z ∧ Lies (.range odd ∪ T) e := by
  obtain ⟨⟨U, le, u, fix⟩, e, i, q⟩ := And.intro o (FormsAsCovers.Tuples.exists_idem Z)
  obtain ⟨g, f, o⟩ := Free.exists_into u (Nominal.lies e) odd
  exact ⟨g • e, by rw [← smul_mul', i], by rw [← fix g f, ← q]; simp, o.mono (Set.union_subset (Set.inter_subset_left.trans le) Set.subset_union_left)⟩

def part (e : 𝐊) (i : ρ) : Submodule 𝐊ᵐᵒᵖ ((R.cone h c m).Row (deg i)) := (QuaternionForms.img (od e)).comap ((F.equiv h c m).toLinearMap ∘ₗ .single _ (fun i => (R.cone h c m).Row (deg i)) i)

def span (e : 𝐊) (b : Deg H) : Submodule 𝐊ᵐᵒᵖ ((R.cone h c m).Row b) := ⨆ (i) (s) (k : s ∈ Y.all.sec ↑(b - deg i)), (F.part h c m e i).map ((R.cone h c m).step k)

theorem span_mono {e f : 𝐊} (l : f ∣ e) (b) : F.span h c m e b ≤ F.span h c m f b :=
  iSup_mono fun _ => iSup₂_mono fun _ _ => Submodule.map_mono (Submodule.comap_mono fun _ n => QuaternionForms.mem_img.2 ((map_dvd od l).trans (QuaternionForms.mem_img.1 n)))

theorem step_span (e : 𝐊) (k : s ∈ Y.all.sec ↑(b - a)) : F.span h c m e a ≤ (F.span h c m e b).comap ((R.cone h c m).step k) :=
  iSup_le fun i => iSup₂_le fun _ l => Submodule.map_le_iff_le_comap.2 fun v n =>
    Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem _ <| Submodule.mem_iSup_of_mem (Y.all.mul_mem_sub l k) ⟨v, n, (Weak.Cone.step_step ..).symm⟩

theorem pi_span {e : 𝐊} (k : ∀ s, od e ∣ R.hide (F.on h c m s) * od e) : Submodule.pi .univ (F.span h c m e <| deg ·) = (QuaternionForms.img (od e)).comap (F.equiv h c m).toLinearMap := by
  have key i j {s} (l : s ∈ Y.all.sec ↑(deg i - deg j)) v (n : F.equiv h c m v ∈ QuaternionForms.img (od e)) : F.equiv h c m (Pi.single i ((R.cone h c m).step l (v j))) ∈ QuaternionForms.img (od e) := by
    have mem a b : Matrix.single i j s a b ∈ Y.all.sec ↑(deg a - deg b) := by rw [single_apply]; split_ifs with e; exacts [e.1 ▸ e.2 ▸ l, zero_mem _]
    have zero {a b : Deg H} {s} (l : s ∈ Y.all.sec ↑(b - a)) (z : s = 0) f : (R.cone h c m).step l f = 0 := by subst z; simpa using (R.cone h c m).step_add l l f
    refine QuaternionForms.mem_img.2 <| ((k (steady mem)).trans (mul_dvd_mul_left _ (QuaternionForms.mem_img.1 n))).trans (dvd_of_eq ((F.equiv_step h c m mem v).symm.trans (congrArg _ (funext fun a => ?_))))
    rw [Fintype.sum_eq_single j fun b n => zero _ (by simp [n.symm]) _]
    obtain rfl | n := eq_or_ne i a
    exacts [by simp, by rw [zero _ (by simp [n]), Pi.single_eq_of_ne' n]]
  have le i : F.span h c m e (deg i) ≤ F.part h c m e i := iSup_le fun j => iSup₂_le fun _ l => by
    rintro _ ⟨w, n, rfl⟩; simpa only [Pi.single_eq_same] using! key i j l (Pi.single j w) n
  refine le_antisymm (fun v n => univ_sum_single v ▸ sum_mem fun i _ => le i (n i trivial)) fun v n i _ => ?_
  have one f : (R.cone h c m).step (Y.all.one_mem_sub (deg i)) f = f := (R.cone h c m).val_injective (F.isConvex i) (Weak.Cone.val_eq ..)
  exact show v i ∈ F.span h c m e (deg i) from Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem (1 : Y.Ring) <| Submodule.mem_iSup_of_mem (Y.all.one_mem_sub _) ⟨_, key i i (Y.all.one_mem_sub _) v n, (one _).trans (one _)⟩

theorem dvd_of_isTrue {V : Tuple A} {Z : c.Sub} (t : V.IsTrue c Z) : ∃ e : 𝐊, e * e = e ∧ e.range = Z m ∧ ∀ x ∈ V.ops, od e ∣ R.hide (c.loc m (A.ι x)) * od e := by
  obtain ⟨T, few, far, sub, keeps⟩ := t
  obtain ⟨e, i, q, o⟩ := exists_proj (sub.lies m)
  refine ⟨e, i, q, fun x n => ?_⟩
  obtain ⟨g, J, f, l, k⟩ := exists_moveHom_loc_smul_eq R (x := fun _ : Unit => x) few (far.mono_left Set.subset_union_left) fun _ => V.isLocal n
  rw [← (k c m).1 e o, ← (k c m).2 (), ← _root_.map_mul]
  exact map_dvd _ (keeps_range.1 (q ▸ keeps _ (V.copy f n) (l ()) m))

end Folding

end Inner

end FormsAsCovers.Summit.Prime
