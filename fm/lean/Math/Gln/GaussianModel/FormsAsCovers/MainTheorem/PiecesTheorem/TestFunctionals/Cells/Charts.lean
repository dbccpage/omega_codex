import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Modules

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P ρ α β K : Type} [Limit.Divisors P] [OpField K] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  [Fintype α] [Fintype β] {deg : ρ → Deg H} {a b u : Deg H} {s : Y.Ring} {y : Subring.center Y.Ring}

theorem gauge_eq {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] (U W : Submodule Kᵐᵒᵖ V) : ParametrisedFamilies.gauge Kᵐᵒᵖ U W = Rk U W :=
  (Rk.top_bot_subtype (U.map W.mkQ)).trans (by rw [Rk.map_bot, Submodule.ker_mkQ])

theorem Rk_idem {e x : K} (i : e * e = e) : Rk (QuaternionForms.img x) (QuaternionForms.img e) = .ofReal ‖(1 - e) * x‖ := by
  rw [← show Rk (QuaternionForms.img ((1 - e) * x)) ⊥ = .ofReal ‖(1 - e) * x‖ from QuaternionForms.Rk_img _, show QuaternionForms.img e = (LinearMap.mulLeft Kᵐᵒᵖ (1 - e)).ker from Submodule.ext fun t => QuaternionForms.mem_img.trans
    ⟨by rintro ⟨t, rfl⟩; simp [← mul_assoc, sub_mul, i], fun z => ⟨t, by simpa [sub_mul, sub_eq_zero] using z⟩⟩, ← Rk.map_bot]
  congr 1; ext; simp [QuaternionForms.mem_img, dvd_def, mul_assoc, eq_comm]

theorem part_ext {V : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} : ∀ {U W : Generic.Part V}, U ≤ W → W ≤ U → U = W
  | ⟨u, _⟩, ⟨w, _⟩, p, q => by obtain rfl : u = w := le_antisymm p q; rfl

theorem rank_mod {V : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (U W : Generic.Part V) (a : α → Deg H) (b : β → Deg H) {s} (m : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) :
    Rk (Generic.matrix (U.mod W) a b s).range ⊥ = Rk ((Submodule.pi .univ (U.row <| a ·)).map (Generic.matrix V a b s)) (.pi .univ (W.row <| b ·)) := by
  let f := LinearMap.piMap fun j => ((U.map W.proj).row (b j)).subtype
  let g := LinearMap.piMap fun j => (W.row (b j)).mkQ
  have key v (k : ∀ i, v i ∈ U.row (a i)) : f (Generic.matrix (U.mod W) a b s fun i => ⟨_, v i, k i, rfl⟩) = g (Generic.matrix V a b s v) := funext fun j => by
    simp only [f, g, Generic.matrix, LinearMap.coe_piMap, Pi.map_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, Generic.Part.act_mod (m _ _)]; rfl
  rw [← Rk.map_eq (f := f) (Function.Injective.piMap fun _ => Subtype.val_injective), Submodule.map_bot,
    show Submodule.pi .univ (W.row <| b ·) = g.ker by ext; simp [g, funext_iff], ← Rk.map_bot]
  congr 1; apply le_antisymm
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    choose v k e using fun i => (w i).2
    exact ⟨_, ⟨v, fun i _ => k i, rfl⟩, (key v k).symm.trans (congrArg (f <| Generic.matrix (U.mod W) a b s ·) (funext fun i => Subtype.ext (e i)))⟩
  · rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩; exact ⟨_, ⟨_, rfl⟩, key v (k · trivial)⟩

namespace Inner.Folding
variable {R : Inner Y H A} {h : B.SplitsAt tripleUltrafilter} (F : R.Folding deg) (p : R.Poles h) {c : B.Cell tripleUltrafilter} {m : ℕ} {e e' : Op (c.Λ m).L}

def whole (e : Op (c.Λ m).L) : Generic.Part (R.module h c m) where
  row a := ⨅ (b : Deg H) (cv : Limit.IsConvex b.1) (s) (k : s ∈ Y.all.sec ↑(b - a)), (F.hull p c m e b).comap ((R.cone h c m).val cv ∘ₗ (R.cone h c m).step k)
  keeps a b x k v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf, (R.cone h c m).act_eq k] at l ⊢
    exact fun _ cv _ n => (congrArg ((R.cone h c m).val cv · ∈ _) ((R.cone h c m).step_step (Tests.Filtration.value_mem k) n v)).mpr (l _ cv _ (Y.all.mul_mem_sub (Tests.Filtration.value_mem k) n))

variable {F p}

theorem mem_whole (cv : Limit.IsConvex a.1) {v} : v ∈ (F.whole p e).row a ↔ (R.cone h c m).val cv v ∈ F.hull p c m e a := by
  simp only [whole, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
  exact ⟨fun l => (congrArg (· ∈ _) (Weak.Cone.val_eq ..)).mp (l a cv 1 (Y.all.one_mem_sub a)), fun l _ q _ k => (R.cone h c m).val_step cv q k v ▸ hull_mem cv q k l⟩

theorem whole_mono : e' ∣ e → F.whole p e ≤ F.whole p e' := by
  rintro ⟨t, rfl⟩
  refine fun _ => iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => Submodule.comap_mono fun v l => mem_hull.2 fun i _ _ _ _ n q k => ?_
  refine Mx.img_le_img.2 ⟨Matrix.diagonal fun _ => od t, ?_⟩ (mem_hull.1 l n q k)
  simp only [slice, _root_.map_mul, ← diagonal_mul_diagonal, Matrix.mul_assoc]

theorem step_iff (k : p.Mem u y) (cv : Limit.IsConvex a.1) {v} : (R.cone h c m).step (mem_step (p.sec k) a) v ∈ (F.whole p e).row (a + u) ↔ v ∈ (F.whole p e).row a := by
  have up := (Poles.joins k cv).2
  rw [mem_whole cv, mem_whole up, (R.cone h c m).val_step cv]
  exact ⟨hull_of_mul k cv, hull_mem cv up (mem_step (p.sec k) a)⟩

theorem IsKept.mem_iff (k : F.IsKept p c m e) {v} : od e ∣ F.equiv h c m v ↔ ∀ i, v i ∈ (F.whole p e).row (deg i) := k.dvd_iff.trans <| forall_congr' fun i => by
  rw [← k.hull_eq, mem_whole (F.isConvex i)]; exact and_iff_right (((R.cone h c m).range_val _).le ⟨_, rfl⟩)

variable (p deg) in
def Reaches (a : Deg H) : Prop := ∃ i u y, p.Mem u y ∧ deg i + u = a

variable (F c m) in
def chart (i) (k : p.Mem u y) : (R.cone h c m).Row (deg i + u) →ₗ[(Op (c.Λ m).L)ᵐᵒᵖ] Op (c.Λ m).L := (F.equiv h c m).toLinearMap ∘ₗ
  .single _ (fun i => (R.cone h c m).Row (deg i)) i ∘ₗ (LinearEquiv.ofBijective _ (Poles.bijective c m k (deg i))).symm.toLinearMap

theorem chart_step (i) (k : p.Mem u y) (v) : F.chart c m i k ((R.cone h c m).step (mem_step (p.sec k) _) v) = F.equiv h c m (Pi.single i v) :=
  congrArg (F.equiv h c m <| Pi.single i ·) ((LinearEquiv.ofBijective _ (Poles.bijective c m k (deg i))).symm_apply_apply v)

theorem IsKept.chart_iff (o : F.IsKept p c m e) (i) (k : p.Mem u y) {v} : od e ∣ F.chart c m i k v ↔ v ∈ (F.whole p e).row _ := by
  obtain ⟨v, rfl⟩ := (Poles.bijective c m k (deg i)).2 v
  rw [chart_step, o.mem_iff, step_iff k (F.isConvex i)]
  exact ⟨fun l => by simpa using l i, fun n l => by obtain rfl | q := eq_or_ne l i; exacts [by simpa, by simp [q]]⟩

theorem exists_op {v z} (i l) (k : p.Mem u y) (n : p.Mem v z) (t : s ∈ Y.all.sec ↑(deg l + v - (deg i + u))) : ∃ x ∈ F.ops p, ∀ c m w,
    F.chart c m l n ((R.cone h c m).step t ((R.cone h c m).step (mem_step (p.sec k) _) (w i))) = R.hide (c.loc m (A.ι x)) * F.equiv h c m w := by
  have J := Poles.joins n (F.isConvex l); have J' : Joins (deg i) (deg l + v) fun _ => s * y.1 := ⟨F.isConvex i, J.2, fun _ => Y.all.mul_mem_sub (mem_step (p.sec k) _) t⟩
  obtain ⟨M, f, q⟩ := Poles.exists_fraction n J.1 J'
  refine ⟨_, .inr ⟨l, i, M, f, rfl⟩, fun c m w => ?_⟩
  obtain ⟨x, e⟩ := ((R.cone h c m).range_val J.1).ge ⟨R.see c m M *ᵥ (R.cone h c m).val J'.1 (w i),
    (mulVec_mulVec ..).trans (congrArg (· *ᵥ _) ((see_matrix_mul c m (act_mem (.one J.1)) f.1).symm.trans (congrArg _ f.2)))⟩
  rw [Weak.Cone.step_step, show (R.cone h c m).step _ (w i) = (R.cone h c m).step (mem_step (p.sec n) _) x from (R.cone h c m).val_injective J.2 (by
    rw [(R.cone h c m).val_step J'.1, (R.cone h c m).val_step J.1, e, mulVec_mulVec]; exact congrArg (· *ᵥ _) ((congrArg (R.see c m) q.symm).trans (see_matrix_mul c m (act_mem J) f.1))), chart_step]
  have uv := congrFun₂ (see_matrix_mul (h := h) c m (M := F.U) (N := F.V) (fun _ _ => κ_ring (F.const _).1) fun _ _ => κ_ring (F.const _).2) () ()
  rw [F.UV, show R.see c m (1 : Matrix Unit Unit _) () () = 1 from (congrArg R.hide ((congrArg (c.loc m) (_root_.map_one A.ι)).trans (h.loc c m).map_one)).trans R.hide.map_one] at uv
  have sum w : F.equiv h c m w = ∑ l, (R.see c m (F.row l) *ᵥ (R.cone h c m).val (F.isConvex l) (w l)) () := by
    rw [sum_congr rfl fun l _ => congrArg (fun v => (R.see c m (F.row l) *ᵥ v) ()) (val_eq w l)]
    nth_rw 1 [← one_mul (F.equiv h c m w), uv, mul_apply, Fintype.sum_sigma]; simp only [mulVec, dotProduct, sum_mul, mul_assoc, Fintype.sum_unique]; rfl
  rw [sum, Fintype.sum_eq_single l fun _ n => by simp [n], Pi.single_eq_same, e, val_eq, mulVec_mulVec, mulVec_mulVec, ← see_matrix_mul c m (F.row_mem l) f.1,
    ← see_matrix_mul c m (mul_mem (F.row_mem l) f.1) (F.col_mem i), mulVec, dotProduct, Fintype.sum_unique]; rfl

variable (F p) in
theorem exists_ranks {a : α → Deg H} {b : β → Deg H} {s} (ra : ∀ i, Reaches deg p (a i)) (rb : ∀ j, Reaches deg p (b j)) (mem : ∀ i j, s i j ∈ Y.all.deg H (b j - a i)) {T : Set Site}
    (few : T.Countable) (out : Disjoint B.rows T) : ∃ x : Matrix β α (Op A.L), (∀ j i, x j i ∈ F.ops p ∧ Lies Tᶜ (x j i)) ∧ ∀ {c : B.Cell tripleUltrafilter} {m e e'}, F.IsKept p c m e →
      F.IsKept p c m e' → e * e = e → Lies (.range odd ∪ even '' (B.rows ∪ T)) e → Lies (.range odd ∪ even '' (B.rows ∪ T)) e' →
        Rk (Generic.matrix ((F.whole p e').mod (F.whole p e)) a b s).range ⊥ = .ofReal (Mx.rk (x.map fun x => (1 - e) * c.loc m (A.ι x) * e')) := by
  choose i u y k ea using ra; choose l v z n eb using rb
  obtain ⟨rfl, rfl⟩ := And.intro (funext ea) (funext eb)
  choose x op val using fun q : β × α => exists_op (F := F) (i q.2) (l q.1) (k q.2) (n q.1) (Tests.Filtration.value_mem (mem q.2 q.1))
  let V := F.tupleAt p 0 (mul_zero _) ⟨∅, subset_rfl, Set.countable_empty, fun g _ => smul_zero g⟩
  obtain ⟨g, J, f, off, same⟩ := exists_moveHom_loc_smul_eq R few out fun q => V.isLocal (op q)
  refine ⟨.of fun j i => g • x (j, i), fun _ _ => ⟨V.copy f (op _), off _⟩, fun {c m e e'} o o' idem on on' => ?_⟩
  have zero {t} : (1 - od e) * t = 0 ↔ od e ∣ t :=
    ⟨fun z => ⟨t, by rwa [one_sub_mul, sub_eq_zero] at z⟩, by rintro ⟨t, rfl⟩; rw [← mul_assoc, one_sub_mul, ← _root_.map_mul, idem, sub_self, zero_mul]⟩
  let φ := LinearMap.piMap fun j => LinearMap.mulLeft _ (1 - od e) ∘ₗ F.chart c m (l j) (n j)
  rw [rank_mod _ _ _ _ mem, ← Weak.Action.rk_map (moveHom J), ← Mx.Rk_img]
  refine (congrArg _ (Submodule.ext fun w => ?_)).trans ((Rk.map_bot φ _).symm.trans (congrArg (Rk · ⊥) ?_))
  · exact .trans (forall_congr' fun j => true_imp_iff.trans (zero.trans (o.chart_iff (l j) (n j))).symm) funext_iff.symm
  choose w eq using (F.equiv h c m).surjective
  generalize hM : Matrix.map _ (moveHom J : Op (c.Λ m).L →+* _) = M
  have key (t : α → _) (w : α → _) (eq : ∀ q, F.equiv h c m (w q) = od e' * t q) :
      φ (Generic.matrix (R.module h c m) _ _ s fun q => (R.cone h c m).step (mem_step (p.sec (k q)) _) (w q (i q))) = M *ᵥ t := funext fun j => by
    simp only [φ, Generic.matrix, LinearMap.coe_piMap, Pi.map_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, (R.cone h c m).act_eq (mem _ _)]
    refine sum_congr rfl fun q _ => (congrArg ((1 - od e) * ·) (val (j, q) c m (w q))).trans ?_
    simp only [← hM, map_apply, of_apply, _root_.map_mul, _root_.map_sub, RingHom.map_one, (same c m).1 _ on, (same c m).1 _ on', (same c m).2, eq, mul_assoc]
  apply le_antisymm
  · rintro _ ⟨_, ⟨v, r, rfl⟩, rfl⟩
    choose v' q using fun q => (Poles.bijective c m (k q) (deg (i q))).2 (v q)
    choose t eq using fun j => (o'.chart_iff (i j) (k j)).2 (r j trivial)
    exact ⟨t, by simpa only [Pi.single_eq_same, q] using! (key t (fun q => Pi.single (i q) (v' q)) fun j => by rw [← eq, ← q, chart_step]).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨_, fun q _ => (step_iff (k q) (F.isConvex _)).2 (o'.mem_iff.1 ⟨t q, eq _⟩ _), rfl⟩, key t _ fun _ => eq _⟩

theorem sum_Rk (k : F.IsKept p c m e) (k' : F.IsKept p c m e') : ∑ i, Rk ((F.whole p e').row (deg i)) ((F.whole p e).row (deg i)) = Rk (QuaternionForms.img (od e')) (QuaternionForms.img (od e)) := by
  have this {e} (k : F.IsKept p c m e) : (Submodule.pi .univ fun i => (F.whole p e).row (deg i)).map (F.equiv h c m).toLinearMap = QuaternionForms.img (od e) := Submodule.ext fun x => by
    obtain ⟨v, rfl⟩ := (F.equiv h c m).surjective x
    rw [Submodule.mem_map_equiv, QuaternionForms.mem_img, k.mem_iff]; simp
  rw [← this k, ← this k', Rk.map_eq (F.equiv h c m).injective, Rk.pi]

end Inner.Folding

end FormsAsCovers.Summit.Prime
