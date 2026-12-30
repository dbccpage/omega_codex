import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.LatticeBasis
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Relations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ApproximateSpanning

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound Matrix
open Free (act act_lim)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β : Type} [OpField K] [OpField F] [Fintype α] [Fintype β] {k l n : ℕ} {u v w : ℝ × ℝ} {ε : ℝ}

namespace Letters.Basis
variable [Consts K F] {R : Letters K F} {S : Twin K F} {𝒪 : Order K F} {Q : R.Λ → Prop} (A : R.Basis S 𝒪 Q k)

abbrev one : Matrix (Fin k) (Fin k) (Up F) := A.P.map (emb _ (Up F))

theorem one_one : A.one * A.one = A.one := by rw [← Matrix.map_mul, A.idem]

omit [Fintype α] in
theorem one_mul_matrix (e : α → R.Λ) : A.one * mx A.G e = mx A.G e := Matrix.ext fun i _ => congrFun (A.fix _) i

theorem ext {Z Z' : Matrix β (Fin k) (Up F)} (h : ∀ e ∈ A.base, Z *ᵥ A.G e = Z' *ᵥ A.G e) : Z * A.one = Z' * A.one :=
  sub_eq_zero.1 <| (Matrix.sub_mul ..).symm.trans <| eq_zero_of_rk fun ε p => by
    obtain ⟨r, e, m, -, f⟩ := A.narrow one_pos p
    have z : (Z - Z') * mx A.G e = 0 := (Matrix.sub_mul ..).trans (sub_eq_zero.2 (Matrix.ext fun i j => congrFun (h _ (m j)) i))
    simpa only [z, Mx.rk_zero, zero_add] using (f.mul (Z - Z')).rk_le

end Letters.Basis

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b c : Deg H} {M : Y.Mod H}

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M) {x : AmbientSpace Y.C F} {s t : I → Y.Ring}

namespace Maps

variable (M a) in
protected def id : T.Maps M a a := ⟨fun _ _ => .id, fun _ _ _ _ _ _ _ _ _ => rfl⟩

variable (M a b) in
def ofSeq (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (o : Lies T.reservedᶜ s) : T.Maps M a b := ⟨fun q _ => (mul M _ _ (s q)).hom, fun q u v w t l k p x => by
  have high (v) : s q ∈ Y.all.sec ↑(b + T.deg v - (a + T.deg v)) := by rw [add_sub_add_right_eq_sub]; exact m q
  refine (Over.mul_mul (Y.sec_le (T.step l) k) (high w) x).trans (.trans ?_ (Over.mul_mul (high v) (Y.sec_le (T.step l) k) x).symm)
  rw [show t * s q = s q * t from funext fun n => (Apart.commute ⟨_, p.apply n, (o.apply q).apply n⟩).eq]⟩

variable {T} (f g : T.Maps M a b) (h : T.Maps M b c)

def trans : T.Maps M a c := ⟨fun q v => h.app q v ∘ₗ f.app q v, fun q _ _ _ _ l m o x => (congrArg _ (f.comm q l m o x)).trans (h.comm q l m o _)⟩

theorem lim_id (x) : (Maps.id a M T).lim L v x = x := by obtain ⟨x, rfl⟩ := L.lim_surjective x; exact lim_lim ..

theorem lim_trans (x) : (f.trans h).lim L v x = h.lim L v (f.lim L v x) := by obtain ⟨x, rfl⟩ := L.lim_surjective x; rw [lim_lim, lim_lim, lim_lim]; rfl

theorem val_ofSeq (m o x) : ((ofSeq (s := s) a b M T m o).lim L v x).1 = L.limit.act (a + T.deg v) (b + T.deg v) (Y.seq s) *ᵥ x.1 := by
  obtain ⟨x, rfl⟩ := L.lim_surjective x
  rw [lim_lim, L.act_lim (by rwa [add_sub_add_right_eq_sub])]; rfl

theorem lim_ofSeq (m o) (k : Y.seq s ∈ Y.wideSec ↑(b - a)) (x) : (ofSeq (s := s) a b M T m o).lim L v x = act L _ _ (Y.seq s) x :=
  Subtype.ext ((val_ofSeq ..).trans (Free.act_val L (by rwa [add_sub_add_right_eq_sub]) x).symm)

end Maps

variable {T} in
def Letter.map (e : T.Letter M a) (f : T.Maps M a b) : T.Letter M b := ⟨e.h, e.ξ, e.good, e.f.trans f⟩

def plain {ξ : I → M.obj a} (g : IsGood S ξ) : T.Letter M a := ⟨a, ξ, g, .id ..⟩

def IsPlain (e : T.Letter M a) : Prop := ∃ ξ g, T.plain (ξ := ξ) g = e

theorem π_plain {ξ : I → M.obj a} (g : IsGood S ξ) (x) : (T.plain g).π L v x = T.π L ξ _ x := Maps.lim_id ..

abbrev letters (a : Deg H) : Letters Y.C F := ⟨fun v => PermutationTwist S.γ (L.mod.obj (a + T.deg v)), T.Letter M a, Letter.ψ L⟩

variable {T} in
theorem ψ_map (e : T.Letter M a) (f : T.Maps M a b) (m : x ∈ S.O v) : (e.map f).ψ L v x = PermutationTwist.map _ (f.lim L v) (e.ψ L v x) :=
  ((e.map f).val_ψ L m).trans ((Maps.lim_trans ..).trans (congrArg (f.lim L v) (e.val_ψ L m).symm))

theorem Rk_letters (a v) : Rk (⊤ : Submodule (Up Y.C)ᵐᵒᵖ ((T.letters L a).M v)) ⊥ = .ofReal (dim M (a + T.deg v)) := by
  rw [← tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds]
  exact (PermutationTwist.Rk_sub S.γ (⊤ : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj (a + T.deg v))) ⊥).trans (ENNReal.ofReal_toReal (Rk_ne_top Module.Finite.fg_top _)).symm

variable {T L} in
theorem kills {e : α → T.Letter M a} {z : α → Up F} (p : ∀ i, S.IsPoly 0 (z i)) (h : ∀ v, ∀ x ∈ S.O v, ∑ i, (e i).ψ L v (z i • x) = 0) : (T.letters L a).Kills S.toTwin e z :=
  (eventually_ge_atTop 0).mono fun _ l => ⟨fun i => (p i).mono ⟨l, l⟩, fun v x m => (Letters.sum_apply ..).trans (h v x (S.O_mono (sub_le_self _ (Prod.mk_le_mk.2 ⟨l, l⟩)) m))⟩

variable [Serves Y.C F]

theorem isRow (a) : (T.letters L a).IsRow S.toTwin := by
  refine ⟨fun {α} _ e v => ?_, (T.Rk_letters L a 1).trans_ne ENNReal.ofReal_ne_top⟩
  obtain ⟨z, poly, big, small⟩ := exists_relations L e v
  have val {w} {x : α → _} (m : ∀ i, x i ∈ S.O w) : PermutationTwist.val (N := L.mod.obj (a + T.deg w)) S.γ ((T.letters L a).sum e w x) = ∑ i, (e i).π L w (S.Θ (x i)) :=
    ((T.letters L a).sum_apply ..).trans (Finset.sum_congr rfl fun i _ => (e i).val_ψ L (m i))
  refine ⟨z, (poly · · |>.2), fun j => ?_, fun x m => (big x (m.1 · trivial) ((val (m.1 · trivial)).symm.trans m.2)).imp fun _ => funext⟩
  filter_upwards [eventually_ge_atTop (v.1 + 2), eventually_ge_atTop (v.2 + 2)] with D l k
  have p (i) := (poly i j).1.mono (w := (D, D)) ⟨by dsimp; linarith, by dsimp; linarith⟩
  exact ⟨p, fun w x m => (val fun i => add_sub_cancel (D, D) w ▸ (p i).mem m).trans (small j m ⟨by dsimp; linarith, by dsimp; linarith⟩)⟩

variable {T L}

theorem Generates.exists_letters (g : T.Generates L a) {t : ℚ} (pos : 0 < t) (p : 0 < ε) :
    ∃ (r : ℕ) (e : Fin r → T.Letter M a), (∀ j, T.IsPlain (e j)) ∧ ∀ n ≥ t, Rk ⊤ ((T.letters L a).image S.toTwin e (n, n)) < .ofReal (ε * area (n, n)) := by
  obtain ⟨r, ξ, good, h⟩ := g.exists_seeds pos (half_pos p)
  refine ⟨r, (T.plain <| good ·), fun _ => ⟨_, _, rfl⟩, fun n l => lt_of_le_of_lt (le_trans (Rk.anti_right ?_) ((PermutationTwist.Rk_sub S.γ ..).trans_le (h n l))) ?_⟩
  · intro y m
    refine Submodule.span_induction (R := Y.flat.Cᵐᵒᵖ) (M := L.mod.obj (a + T.deg (n, n))) (x := y)
      (p := fun y _ => (PermutationTwist.val S.γ).symm y ∈ (T.letters L a).image S.toTwin (T.plain <| good ·) (n, n)) ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun c y _ m => ?_) m
    · rintro _ ⟨j, x, m, rfl⟩
      refine ⟨Pi.single j (S.Θ x), fun i _ => by rw [Pi.single_apply]; split_ifs; exacts [S.Θ_mem m, Submodule.zero_mem _], ?_⟩
      rw [Letters.sum_apply, Fintype.sum_eq_single j fun i n => by rw [Pi.single_eq_of_ne n, LinearMap.map_zero], Pi.single_eq_same]
      exact (Letter.val_ψ L _ (S.Θ_mem m)).trans (by rw [S.Θ_Θ m, π_plain]; rfl)
    · rw [← op_unop c, ← S.smul_smul c.unop]; exact Submodule.smul_mem _ (op (S.γ • c.unop : Up Y.C)) m
  have z : (0 : ℝ) < n := mod_cast pos.trans_le l
  rw [area_diag z.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; gcongr; linarith

variable (T L) in
abbrev Frame (𝒪 : Order Y.C F) (a : Deg H) (k : ℕ) := (T.letters L a).Basis S.toTwin 𝒪 T.IsPlain k

theorem Generates.nonempty_frame (g : T.Generates L a) (𝒪) (h : ∀ r > (k : ℝ), ∃ v, 0 < area v ∧ dim M (a + T.deg v) ≤ r * area v) : Nonempty (T.Frame L 𝒪 a k) := by
  obtain ⟨_, G, c⟩ := (T.isRow L a).exists_coords
  refine c.nonempty_basis (T.isRow L a) 𝒪 (fun p q => let ⟨r, e, a, b⟩ := g.exists_letters p q; ⟨r, e, a, b _ le_rfl⟩) fun α _ e => le_of_forall_gt_imp_ge_of_dense fun r lt => ?_
  obtain ⟨v, p, l⟩ := h r lt
  exact le_of_mul_le_mul_right (((ENNReal.ofReal_le_ofReal_iff dim_nonneg).1 ((S.le_Rk_image _ v).trans <| (c.obeys.Rk_image_le (T.isRow L a) e v).trans <|
    (Rk.mono_left le_top).trans (T.Rk_letters L a v).le)).trans l) p

variable {𝒪 : Order Y.C F} (A : T.Frame L 𝒪 a k) (B : T.Frame L 𝒪 b l) (C : T.Frame L 𝒪 c n) (f : T.Maps M a b)
omit [Serves Y.C F]

theorem exists_mat : ∃ Z : Matrix (Fin l) (Fin k) (Up F), Z * A.one = Z ∧ ∀ e : T.Letter M a, Z *ᵥ A.G e = B.G (e.map f) := by
  obtain ⟨Z, e⟩ := A.coords.univ (G' := fun e => B.G (Letter.map e f)) fun α _ e z h => B.coords.obeys (e := fun i => Letter.map (e i) f) <| h.mono fun D h => ⟨h.1, fun v x m => by
    refine .trans ?_ ((congrArg (PermutationTwist.map S.γ (f.lim L v)) (h.2 v x m)).trans (LinearMap.map_zero _))
    rw [Letters.sum_apply, Letters.sum_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => ψ_map L _ f (add_sub_cancel (D, D) v ▸ (h.1 i).mem m)⟩
  exact ⟨Z * A.one, by rw [Matrix.mul_assoc, A.one_one], fun x => by rw [← mulVec_mulVec, A.fix, e]⟩

def mat : Matrix (Fin l) (Fin k) (Up F) := (exists_mat A B f).choose

theorem mat_one : mat A B f * A.one = mat A B f := (exists_mat A B f).choose_spec.1

theorem mat_G (e : T.Letter M a) : mat A B f *ᵥ A.G e = B.G (e.map f) := (exists_mat A B f).choose_spec.2 e

omit [Fintype α] in
theorem mat_mul_matrix (e : α → T.Letter M a) : mat A B f * mx A.G e = mx B.G fun i => (e i).map f := Matrix.ext fun i _ => congrFun (mat_G ..) i

variable {A B f} in
theorem mat_eq {Z : Matrix (Fin l) (Fin k) (Up F)} (h : ∀ e ∈ A.base, Z *ᵥ A.G e = B.G (Letter.map e f)) : mat A B f = Z * A.one :=
  (mat_one ..).symm.trans (A.ext fun e m => (mat_G ..).trans (h e m).symm)

theorem one_mat : B.one * mat A B f = mat A B f := by
  nth_rw 1 [← mat_one]; rw [← Matrix.mul_assoc]; exact (mat_eq fun e _ => by rw [← mulVec_mulVec, mat_G, B.fix]).symm

variable {f} in
theorem mat_add {g h : T.Maps M a b} (e : ∀ v x, h.lim L v x = f.lim L v x + g.lim L v x) : mat A B h = mat A B f + mat A B g := by
  rw [mat_eq (Z := mat A B f + mat A B g) fun y _ => ?_, Matrix.add_mul, mat_one, mat_one]
  have := B.coords.obeys (kills (e := ![Letter.map y f, Letter.map y g, Letter.map y h]) (z := ![1, 1, -1]) (fun i => by fin_cases i; exacts [.one, .one, .neg .one]) fun v x m => by
    simp only [Fin.sum_univ_three, cons_val, neg_smul, one_smul, LinearMap.map_neg, ψ_map L _ _ m]; exact add_neg_eq_zero.2 (e ..).symm)
  rw [add_mulVec, mat_G, mat_G]
  exact funext fun i => by simpa [mulVec, dotProduct, Fin.sum_univ_three, add_neg_eq_zero] using congrFun this i

theorem G_eq {e e' : T.Letter M b} {z} (p : S.IsPoly 0 z) (h : ∀ v, ∀ x ∈ S.O v, e.ψ L v (z • x) = e'.ψ L v x) (i) : B.G e i * z = B.G e' i := by
  have := B.coords.obeys (kills (e := ![e, e']) (z := ![z, -1]) (Fin.forall_fin_two.2 ⟨p, .neg .one⟩) fun v x m => by
    simp only [Fin.sum_univ_two, cons_val, neg_smul, one_smul, LinearMap.map_neg, h v x m, add_neg_cancel])
  simpa [mulVec, dotProduct, add_neg_eq_zero] using congrFun this i

variable {f} in
theorem mat_mul {g : T.Maps M b c} {h : T.Maps M a c} (e : ∀ v x, h.lim L v x = g.lim L v (f.lim L v x)) : mat B C g * mat A B f = mat A C h := by
  rw [mat_eq (f := h) (Z := mat B C g * mat A B f) fun y _ => ?_, Matrix.mul_assoc, mat_one]
  rw [← mulVec_mulVec, mat_G, mat_G]
  exact funext fun i => (_root_.mul_one _).symm.trans (G_eq C .one (fun v x m => by simp only [one_smul, ψ_map L _ _ m]; exact (e ..).symm) i)

variable (T) in
theorem up_emb (c : Up Y.C) : up T.ι (emb _ (Up F) c) = emb Y.flat.C Y.flat.Fn c := by
  obtain ⟨c, rfl⟩ := mk₃_surjective c
  rw [emb_mk₃, up_mk]; simp only [T.const]; exact (emb_mk₃ c).symm

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.seq_smul (g : 𝔖) (s : I → Y.Ring) : Y.seq (g • s) = g • Y.seq s :=
  .trans (congrArg mk₃ (funext fun _ => fn_smul ..)) (smul_mk₃ ..).symm

variable (T) in
theorem emb_mem (c : Y.flat.C) : emb _ Y.flat.Fn c ∈ Y.wideSec (T.deg 0) := by
  obtain ⟨c, rfl⟩ := mk₃_surjective c
  choose t e using fun q => UltraPower.mk_surjective late (c q)
  refine Set.mem_of_eq_of_mem (emb_mk₃ c) ?_
  simpa only [seq_apply, fn_const, e] using! Free.seq_mem (s := (Y.const <| t ·)) (fun _ => Y.sec_le (T.nonneg le_rfl) (Y.const_mem_sec _)) (T.isConvex le_rfl)

def Letter.IsOdd (L : Flat fun _ => M) (e : T.Letter M a) : Prop := ∀ ⦃v x⦄, x ∈ S.O v → T.Sends L e.ξ x (e.π L v x)

theorem IsPlain.isOdd {e : T.Letter M a} : T.IsPlain e → e.IsOdd L := by rintro ⟨ξ, g, rfl⟩ v x m; rw [π_plain]; exact T.sends L g m

theorem G_const {c : Up Y.C} {f : T.Maps M a a} (o : Lies T.reservedᶜ c) (h : ∀ v x, f.lim L v x = act L _ _ (emb Y.flat.C Y.flat.Fn c) x) {e : T.Letter M a}
    (odd : e.IsOdd L) (i) : A.G (e.map f) i = A.G e i * emb _ _ c := by
  obtain ⟨c, rfl, off⟩ : ∃ x, mk₃ x = c ∧ ∀ q, Lies (S.A ∪ S.B)ᶜ (x q) := by
    obtain ⟨U, le, count, o⟩ := o.exists_countable
    obtain ⟨g, fix, l⟩ := Free.exists_into count (Nominal.lies (rep c)) T.free
    exact ⟨g • rep c, (smul_mk₃ g _).symm.trans (by rw [mk_rep, o.fixed fix]),
      (l.mono ((Set.union_subset (Set.inter_subset_left.trans le) T.off_free.subset_compl_right).trans (Set.compl_subset_compl.2 Set.subset_union_left))).apply⟩
  have p := S.isPoly_const fun q => (off q).mono (by simp)
  refine (G_eq A p (fun v x k => ?_) i).symm
  have mem {x} (k : x ∈ S.O v) := zero_add v ▸ p.mem k
  rw [ψ_map L _ _ k]
  refine (Letter.val_ψ L _ (mem k)).trans (.trans ?_ (congrArg (f.lim L v) (Letter.val_ψ L _ k).symm))
  rw [S.Θ_eq ((S.Θ_spec k).1.const off), h, ← T.up_emb]
  exact (odd (S.Θ_mem k)).eq_act e.good (wideSec_mono (T.step (add_zero v).le) (T.up_emb _ ▸ T.emb_mem _)) (odd (mem (S.Θ_mem k)))

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
